#pragma GCC visibility push(default)
extern "C" double hsh_abs_f(double a0) { return f_rt_abi_hsh_abs_f(a0); }
extern "C" int64_t hsh_abs_i(int64_t a0) { return (int64_t)f_rt_abi_hsh_abs_i((int64_t)a0); }
extern "C" void* hsh_alloc_ex(uint64_t a0) { return (void*)(intptr_t)f_rt_abi_hsh_alloc_ex((int64_t)a0); }
extern "C" int64_t hsh_append_file(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_append_file(hs::Str(a0), hs::Str(a1)); }
extern "C" void* hsh_arc_downgrade(void* a0) { return (void*)(intptr_t)f_rt_abi_hsh_arc_downgrade((int64_t)(intptr_t)a0); }
extern "C" void* hsh_arc_upgrade(void* a0) { return (void*)(intptr_t)f_rt_abi_hsh_arc_upgrade((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_arc_weak_count(void* a0) { return (int64_t)f_rt_abi_hsh_arc_weak_count((int64_t)(intptr_t)a0); }
extern "C" void hsh_arc_weak_release(void* a0) { f_rt_abi_hsh_arc_weak_release((int64_t)(intptr_t)a0); }
extern "C" void* hsh_arena_alloc(HshArena* a0, uint64_t a1) { return (void*)(intptr_t)f_rt_abi_hsh_arena_alloc((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_arena_capacity() { return (int64_t)f_rt_abi_hsh_arena_capacity(); }
extern "C" int64_t hsh_arena_checkpoint() { return (int64_t)f_rt_abi_hsh_arena_checkpoint(); }
extern "C" void hsh_arena_free(HshArena* a0) { f_rt_abi_hsh_arena_free((int64_t)(intptr_t)a0); }
extern "C" HshArena* hsh_arena_new(uint64_t a0) { return (HshArena*)(intptr_t)f_rt_abi_hsh_arena_new((int64_t)a0); }
extern "C" HshArena* hsh_arena_new_kind(uint64_t a0, int64_t a1) { return (HshArena*)(intptr_t)f_rt_abi_hsh_arena_new_kind((int64_t)a0, (int64_t)a1); }
extern "C" HshArena* hsh_arena_pop_current() { return (HshArena*)(intptr_t)f_rt_abi_hsh_arena_pop_current(); }
extern "C" void hsh_arena_push_current(HshArena* a0) { f_rt_abi_hsh_arena_push_current((int64_t)(intptr_t)a0); }
extern "C" void hsh_arena_rewind(int64_t a0) { f_rt_abi_hsh_arena_rewind((int64_t)a0); }
extern "C" int64_t hsh_arena_used() { return (int64_t)f_rt_abi_hsh_arena_used(); }
extern "C" void* hsh_args_alloc(int64_t a0) { return (void*)(intptr_t)f_rt_abi_hsh_args_alloc((int64_t)a0); }
extern "C" void hsh_args_free(void* a0) { f_rt_abi_hsh_args_free((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_args_get(void* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_args_get((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void hsh_args_set(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_args_set((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" HshArray* hsh_array_concat(HshArray * a0, HshArray * a1) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_concat((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" HshArray* hsh_array_contains(HshArray * a0, int64_t a1) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_contains((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void hsh_array_drop(void* a0) { f_rt_abi_hsh_array_drop((int64_t)(intptr_t)a0); }
extern "C" void hsh_array_free(void* a0) { f_rt_abi_hsh_array_free((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_array_get(HshArray * a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_array_get((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" hsh_string hsh_array_join(HshArray * a0, hsh_string a1) { return (hsh_string)f_rt_abi_arrays_hsh_array_join((int64_t)(intptr_t)a0, hs::Str(a1)).p; }
extern "C" int64_t hsh_array_len(HshArray * a0) { return (int64_t)f_rt_abi_hsh_array_len((int64_t)(intptr_t)a0); }
extern "C" HshArray* hsh_array_new() { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_new(); }
extern "C" HshArray* hsh_array_push(HshArray * a0, int64_t a1) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_push((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" HshArray* hsh_array_push_str(HshArray * a0, const char * a1) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_push_str((int64_t)(intptr_t)a0, hs::Str(a1)); }
extern "C" int64_t hsh_array_remove(HshArray * a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_array_remove((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" HshArray* hsh_array_set(HshArray * a0, int64_t a1, int64_t a2) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_set((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" HshArray* hsh_array_slice(HshArray * a0, int64_t a1, int64_t a2) { return (HshArray*)(intptr_t)f_rt_abi_hsh_array_slice((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" void hsh_assert(int8_t a0, hsh_string a1) { f_rt_abi_hsh_assert((int64_t)a0, hs::Str(a1)); }
extern "C" double hsh_atof(hsh_string a0) { return f_rt_abi_hsh_atof(hs::Str(a0)); }
extern "C" double hsh_atof_export(hsh_string a0) { return f_rt_abi_hsh_atof_export(hs::Str(a0)); }
extern "C" int64_t hsh_atoll(hsh_string a0) { return (int64_t)f_rt_abi_hsh_atoll(hs::Str(a0)); }
extern "C" int64_t hsh_atoll_export(hsh_string a0) { return (int64_t)f_rt_abi_hsh_atoll_export(hs::Str(a0)); }
extern "C" hsh_string hsh_base64_decode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_base64_decode(hs::Str(a0)).p; }
extern "C" HshArray* hsh_base64_decode_bytes(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_base64_decode_bytes(hs::Str(a0)); }
extern "C" hsh_string hsh_base64_encode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_base64_encode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_base64url_decode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_base64url_decode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_base64url_encode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_base64url_encode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_bold(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_bold(hs::Str(a0)).p; }
extern "C" HshArray* hsh_bytes_concat(HshArray* a0, HshArray* a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_bytes_concat((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" void hsh_bytes_free(uint8_t* a0) { f_rt_abi_hsh_bytes_free((int64_t)(intptr_t)a0); }
extern "C" HshArray* hsh_bytes_from_ints(HshArray* a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_bytes_from_ints((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_bytes_len(HshArray* a0) { return (int64_t)f_rt_abi_arrays_hsh_bytes_len((int64_t)(intptr_t)a0); }
extern "C" HshArray* hsh_bytes_to_ints(HshArray* a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_bytes_to_ints((int64_t)(intptr_t)a0); }
extern "C" hsh_string hsh_bytes_to_str_lossy(HshArray* a0) { return (hsh_string)f_rt_abi_arrays_hsh_bytes_to_str_lossy((int64_t)(intptr_t)a0).p; }
extern "C" const char* hsh_bytes_to_string(HshArray * a0, int64_t a1) { return (const char*)f_rt_abi_arrays_hsh_bytes_to_string((int64_t)(intptr_t)a0, (int64_t)a1).p; }
extern "C" double hsh_ceil(double a0) { return f_rt_abi_hsh_ceil(a0); }
extern "C" hsh_string hsh_char_code_to_str(int64_t a0) { return (hsh_string)f_rt_abi_hsh_char_code_to_str((int64_t)a0).p; }
extern "C" int64_t hsh_chdir(hsh_string a0) { return (int64_t)f_rt_abi_hsh_chdir(hs::Str(a0)); }
extern "C" int64_t hsh_closure_call1(HshClosure* a0, int64_t a1) { return (int64_t)f_rt_abi_indirect_hsh_closure_call1((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_closure_call2(HshClosure* a0, int64_t a1, int64_t a2) { return (int64_t)f_rt_abi_indirect_hsh_closure_call2((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" HshClosure* hsh_closure_create(int64_t a0, int64_t a1, int64_t a2, int64_t a3, int64_t a4, int64_t a5, int64_t a6, int64_t a7, int64_t a8, int64_t a9) { return (HshClosure*)(intptr_t)f_rt_abi_hsh_closure_create((int64_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)a3, (int64_t)a4, (int64_t)a5, (int64_t)a6, (int64_t)a7, (int64_t)a8, (int64_t)a9); }
extern "C" void hsh_conc_chan_close(int64_t a0) { f_rt_abi_indirect_hsh_conc_chan_close((int64_t)a0); }
extern "C" int64_t hsh_conc_chan_len(int64_t a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_len((int64_t)a0); }
extern "C" int64_t hsh_conc_chan_new(int64_t a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_new((int64_t)a0); }
extern "C" int64_t hsh_conc_chan_ready(int64_t a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_ready((int64_t)a0); }
extern "C" int64_t hsh_conc_chan_recv(int64_t a0, int64_t a1, int64_t a2, int64_t* a3) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_recv((int64_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)(intptr_t)a3); }
extern "C" int64_t hsh_conc_chan_select(int64_t* a0, int64_t a1, int64_t a2, int64_t a3, int64_t* a4) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_select((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)a3, (int64_t)(intptr_t)a4); }
extern "C" int64_t hsh_conc_chan_send(int64_t a0, int64_t a1, int64_t a2, int64_t a3) { return (int64_t)f_rt_abi_indirect_hsh_conc_chan_send((int64_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)a3); }
extern "C" void hsh_conc_cond_broadcast(void* a0) { f_rt_abi_indirect_hsh_conc_cond_broadcast((int64_t)(intptr_t)a0); }
extern "C" void hsh_conc_cond_free(void* a0) { f_rt_abi_indirect_hsh_conc_cond_free((int64_t)(intptr_t)a0); }
extern "C" void* hsh_conc_cond_new() { return (void*)(intptr_t)f_rt_abi_indirect_hsh_conc_cond_new(); }
extern "C" void hsh_conc_cond_signal(void* a0) { f_rt_abi_indirect_hsh_conc_cond_signal((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_conc_cond_timedwait(void* a0, void* a1, int64_t a2) { return (int64_t)f_rt_abi_indirect_hsh_conc_cond_timedwait((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1, (int64_t)a2); }
extern "C" void hsh_conc_cond_wait(void* a0, void* a1) { f_rt_abi_indirect_hsh_conc_cond_wait((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" void hsh_conc_group_cancel(int64_t a0) { f_rt_abi_indirect_hsh_conc_group_cancel((int64_t)a0); }
extern "C" int64_t hsh_conc_group_cancelled(int64_t a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_group_cancelled((int64_t)a0); }
extern "C" hsh_string hsh_conc_group_error(int64_t a0) { return (hsh_string)f_rt_abi_indirect_hsh_conc_group_error((int64_t)a0).p; }
extern "C" int64_t hsh_conc_group_join(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_indirect_hsh_conc_group_join((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_conc_group_new(int64_t a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_group_new((int64_t)a0); }
extern "C" int64_t hsh_conc_group_spawn(int64_t a0, void* a1, void* a2) { return (int64_t)f_rt_abi_indirect_hsh_conc_group_spawn((int64_t)a0, (int64_t)(intptr_t)a1, (int64_t)(intptr_t)a2); }
extern "C" void hsh_conc_mutex_free(void* a0) { f_rt_abi_indirect_hsh_conc_mutex_free((int64_t)(intptr_t)a0); }
extern "C" void hsh_conc_mutex_lock(void* a0) { f_rt_abi_indirect_hsh_conc_mutex_lock((int64_t)(intptr_t)a0); }
extern "C" void* hsh_conc_mutex_new() { return (void*)(intptr_t)f_rt_abi_indirect_hsh_conc_mutex_new(); }
extern "C" int64_t hsh_conc_mutex_trylock(void* a0) { return (int64_t)f_rt_abi_indirect_hsh_conc_mutex_trylock((int64_t)(intptr_t)a0); }
extern "C" void hsh_conc_mutex_unlock(void* a0) { f_rt_abi_indirect_hsh_conc_mutex_unlock((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_conc_sleep(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_indirect_hsh_conc_sleep((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_conv_float_to_int(double a0) { return (int64_t)f_rt_abi_hsh_conv_float_to_int(a0); }
extern "C" hsh_string hsh_conv_int_to_hex(int64_t a0) { return (hsh_string)f_rt_abi_hsh_conv_int_to_hex((int64_t)a0).p; }
extern "C" double hsh_cos(double a0) { return f_rt_abi_hsh_cos(a0); }
extern "C" hsh_string hsh_crypto_argon2_hash(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_argon2_hash(hs::Str(a0)).p; }
extern "C" int64_t hsh_crypto_argon2_verify(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_crypto_argon2_verify(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_crypto_blake3(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_blake3(hs::Str(a0)).p; }
extern "C" int64_t hsh_crypto_bytes_eq(HshArray* a0, HshArray* a1) { return (int64_t)f_rt_abi_arrays_hsh_crypto_bytes_eq((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" hsh_string hsh_crypto_hmac_sha256(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_crypto_hmac_sha256(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_crypto_hmac_sha256_b64url(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_crypto_hmac_sha256_b64url(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_crypto_hmac_sha512(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_crypto_hmac_sha512(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_crypto_md5(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_md5(hs::Str(a0)).p; }
extern "C" HshArray* hsh_crypto_pbkdf2(hsh_string a0, HshArray* a1, int64_t a2, int64_t a3) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_crypto_pbkdf2(hs::Str(a0), (int64_t)(intptr_t)a1, (int64_t)a2, (int64_t)a3); }
extern "C" HshArray* hsh_crypto_random_bytes(int64_t a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_crypto_random_bytes((int64_t)a0); }
extern "C" hsh_string hsh_crypto_sha1(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_sha1(hs::Str(a0)).p; }
extern "C" hsh_string hsh_crypto_sha256(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_sha256(hs::Str(a0)).p; }
extern "C" hsh_string hsh_crypto_sha256_bytes(HshArray* a0) { return (hsh_string)f_rt_abi_arrays_hsh_crypto_sha256_bytes((int64_t)(intptr_t)a0).p; }
extern "C" hsh_string hsh_crypto_sha512(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_crypto_sha512(hs::Str(a0)).p; }
extern "C" HshArray* hsh_crypto_xor_bytes(HshArray* a0, HshArray* a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_crypto_xor_bytes((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" hsh_string hsh_cyan_text(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_cyan_text(hs::Str(a0)).p; }
extern "C" int64_t hsh_date_add_days(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_date_add_days((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_date_add_hours(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_date_add_hours((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_date_day(int64_t a0) { return (int64_t)f_rt_abi_hsh_date_day((int64_t)a0); }
extern "C" int64_t hsh_date_diff_days(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_date_diff_days((int64_t)a0, (int64_t)a1); }
extern "C" hsh_string hsh_date_format(int64_t a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_date_format((int64_t)a0, hs::Str(a1)).p; }
extern "C" int64_t hsh_date_month(int64_t a0) { return (int64_t)f_rt_abi_hsh_date_month((int64_t)a0); }
extern "C" int64_t hsh_date_parse(hsh_string a0) { return (int64_t)f_rt_abi_hsh_date_parse(hs::Str(a0)); }
extern "C" hsh_string hsh_date_weekday(int64_t a0) { return (hsh_string)f_rt_abi_hsh_date_weekday((int64_t)a0).p; }
extern "C" int64_t hsh_date_year(int64_t a0) { return (int64_t)f_rt_abi_hsh_date_year((int64_t)a0); }
extern "C" int64_t hsh_db_col_bool(HshArray* a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_db_col_bool((int64_t)(intptr_t)a0, hs::Str(a1)); }
extern "C" double hsh_db_col_float(HshArray* a0, hsh_string a1) { return f_rt_abi_hsh_db_col_float((int64_t)(intptr_t)a0, hs::Str(a1)); }
extern "C" int64_t hsh_db_col_int(HshArray* a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_db_col_int((int64_t)(intptr_t)a0, hs::Str(a1)); }
extern "C" int64_t hsh_db_col_is_null(HshArray* a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_db_col_is_null((int64_t)(intptr_t)a0, hs::Str(a1)); }
extern "C" hsh_string hsh_db_col_str(HshArray* a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_db_col_str((int64_t)(intptr_t)a0, hs::Str(a1)).p; }
extern "C" hsh_string hsh_dim_text(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_dim_text(hs::Str(a0)).p; }
extern "C" int64_t hsh_dir_create(const char * a0) { return (int64_t)f_rt_abi_hsh_dir_create(hs::Str(a0)); }
extern "C" int64_t hsh_dir_exists(const char * a0) { return (int64_t)f_rt_abi_hsh_dir_exists(hs::Str(a0)); }
extern "C" int64_t hsh_dir_remove_all(const char * a0) { return (int64_t)f_rt_abi_hsh_dir_remove_all(hs::Str(a0)); }
extern "C" const char* hsh_dns_resolve(const char * a0) { return (const char*)f_rt_abi_hsh_dns_resolve(hs::Str(a0)).p; }
extern "C" hsh_string hsh_dns_system_server() { return (hsh_string)f_rt_abi_hsh_dns_system_server().p; }
extern "C" int64_t hsh_ends_with(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_ends_with(hs::Str(a0), hs::Str(a1)); }
extern "C" HshArray* hsh_env_args() { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_env_args(); }
extern "C" hsh_string hsh_env_get(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_env_get(hs::Str(a0)).p; }
extern "C" hsh_string hsh_env_home() { return (hsh_string)f_rt_abi_hsh_env_home().p; }
extern "C" hsh_string hsh_env_read_line() { return (hsh_string)f_rt_abi_hsh_env_read_line().p; }
extern "C" int64_t hsh_env_remove(hsh_string a0) { return (int64_t)f_rt_abi_hsh_env_remove(hs::Str(a0)); }
extern "C" HshArray* hsh_env_vars() { return (HshArray*)(intptr_t)f_rt_abi_hsh_env_vars(); }
extern "C" hsh_string hsh_exec1(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_exec1(hs::Str(a0)).p; }
extern "C" hsh_string hsh_exec2(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_exec2(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_exec3(hsh_string a0, hsh_string a1, hsh_string a2) { return (hsh_string)f_rt_abi_hsh_exec3(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" hsh_string hsh_exec4(hsh_string a0, hsh_string a1, hsh_string a2, hsh_string a3) { return (hsh_string)f_rt_abi_hsh_exec4(hs::Str(a0), hs::Str(a1), hs::Str(a2), hs::Str(a3)).p; }
extern "C" int64_t hsh_file_delete(const char * a0) { return (int64_t)f_rt_abi_hsh_file_delete(hs::Str(a0)); }
extern "C" int64_t hsh_file_exists(hsh_string a0) { return (int64_t)f_rt_abi_hsh_file_exists(hs::Str(a0)); }
extern "C" int64_t hsh_file_size(hsh_string a0) { return (int64_t)f_rt_abi_hsh_file_size(hs::Str(a0)); }
extern "C" char* hsh_float_to_string(double a0) { return (char*)f_rt_abi_hsh_float_to_string(a0).p; }
extern "C" double hsh_floor(double a0) { return f_rt_abi_hsh_floor(a0); }
extern "C" void hsh_flush() { f_rt_abi_hsh_flush(); }
extern "C" int64_t hsh_fs_copy(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_fs_copy(hs::Str(a0), hs::Str(a1)); }
extern "C" HshArray* hsh_fs_list_dir(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_fs_list_dir(hs::Str(a0)); }
extern "C" int64_t hsh_fs_modified_time(hsh_string a0) { return (int64_t)f_rt_abi_hsh_fs_modified_time(hs::Str(a0)); }
extern "C" HshArray* hsh_fs_read_bytes(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_fs_read_bytes(hs::Str(a0)); }
extern "C" HshArray* hsh_fs_read_lines(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_fs_read_lines(hs::Str(a0)); }
extern "C" int64_t hsh_fs_rmdir(hsh_string a0) { return (int64_t)f_rt_abi_hsh_fs_rmdir(hs::Str(a0)); }
extern "C" hsh_string hsh_fs_temp_file(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_fs_temp_file(hs::Str(a0)).p; }
extern "C" HshArray* hsh_fs_walk(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_fs_walk(hs::Str(a0)); }
extern "C" int64_t hsh_fs_write_bytes(hsh_string a0, HshArray * a1) { return (int64_t)f_rt_abi_arrays_hsh_fs_write_bytes(hs::Str(a0), (int64_t)(intptr_t)a1); }
extern "C" hsh_string hsh_getcwd() { return (hsh_string)f_rt_abi_hsh_getcwd().p; }
extern "C" hsh_string hsh_getenv(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_getenv(hs::Str(a0)).p; }
extern "C" int64_t hsh_getpid() { return (int64_t)f_rt_abi_hsh_getpid(); }
extern "C" hsh_string hsh_green_text(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_green_text(hs::Str(a0)).p; }
extern "C" hsh_string hsh_hex_decode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_hex_decode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_hex_encode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_hex_encode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_hex_encode_bytes(HshArray* a0) { return (hsh_string)f_rt_abi_arrays_hsh_hex_encode_bytes((int64_t)(intptr_t)a0).p; }
extern "C" hsh_string hsh_hex_xor(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_hex_xor(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_hostname() { return (hsh_string)f_rt_abi_hsh_hostname().p; }
extern "C" hsh_string hsh_http_get(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_http_get(hs::Str(a0)).p; }
extern "C" hsh_string hsh_http_post(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_http_post(hs::Str(a0), hs::Str(a1)).p; }
extern "C" int64_t* hsh_http_request(hsh_string a0, hsh_string a1, hsh_string a2) { return (int64_t*)(intptr_t)f_rt_abi_hsh_http_request(hs::Str(a0), hs::Str(a1), hs::Str(a2)); }
extern "C" hsh_string hsh_int_to_str(int64_t a0) { return (hsh_string)f_rt_abi_hsh_int_to_str((int64_t)a0).p; }
extern "C" char* hsh_int_to_string(int64_t a0) { return (char*)f_rt_abi_hsh_int_to_string((int64_t)a0).p; }
extern "C" hsh_string hsh_io_read_char() { return (hsh_string)f_rt_abi_hsh_io_read_char().p; }
extern "C" int64_t hsh_is_dir(hsh_string a0) { return (int64_t)f_rt_abi_hsh_is_dir(hs::Str(a0)); }
extern "C" int64_t hsh_is_file(hsh_string a0) { return (int64_t)f_rt_abi_hsh_is_file(hs::Str(a0)); }
extern "C" const char* hsh_json_get(const char * a0, const char * a1) { return (const char*)f_rt_abi_hsh_json_get(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_json_set_str(hsh_string a0, hsh_string a1, hsh_string a2) { return (hsh_string)f_rt_abi_hsh_json_set_str(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" void hsh_map_clear(HshMap* a0) { f_rt_abi_hsh_map_clear((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_map_get(HshMap* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_map_get((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_map_has(HshMap* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_map_has((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" HshArray* hsh_map_keys(HshMap* a0) { return (HshArray*)(intptr_t)f_rt_abi_hsh_map_keys((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_map_len(HshMap* a0) { return (int64_t)f_rt_abi_hsh_map_len((int64_t)(intptr_t)a0); }
extern "C" HshMap* hsh_map_new(int64_t a0) { return (HshMap*)(intptr_t)f_rt_abi_hsh_map_new((int64_t)a0); }
extern "C" int64_t hsh_map_remove(HshMap* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_map_remove((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void hsh_map_set(HshMap* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_map_set((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" HshArray* hsh_map_values(HshMap* a0) { return (HshArray*)(intptr_t)f_rt_abi_hsh_map_values((int64_t)(intptr_t)a0); }
extern "C" double hsh_math_acos(double a0) { return f_rt_abi_hsh_math_acos(a0); }
extern "C" double hsh_math_asin(double a0) { return f_rt_abi_hsh_math_asin(a0); }
extern "C" double hsh_math_atan(double a0) { return f_rt_abi_hsh_math_atan(a0); }
extern "C" double hsh_math_atan2(double a0, double a1) { return f_rt_abi_hsh_math_atan2(a0, a1); }
extern "C" double hsh_math_exp(double a0) { return f_rt_abi_hsh_math_exp(a0); }
extern "C" double hsh_math_log(double a0) { return f_rt_abi_hsh_math_log(a0); }
extern "C" double hsh_math_log10(double a0) { return f_rt_abi_hsh_math_log10(a0); }
extern "C" double hsh_math_log2(double a0) { return f_rt_abi_hsh_math_log2(a0); }
extern "C" double hsh_math_round(double a0) { return f_rt_abi_hsh_math_round(a0); }
extern "C" double hsh_math_trunc(double a0) { return f_rt_abi_hsh_math_trunc(a0); }
extern "C" double hsh_max_f(double a0, double a1) { return f_rt_abi_hsh_max_f(a0, a1); }
extern "C" int64_t hsh_max_i(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_max_i((int64_t)a0, (int64_t)a1); }
extern "C" double hsh_min_f(double a0, double a1) { return f_rt_abi_hsh_min_f(a0, a1); }
extern "C" int64_t hsh_min_i(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_min_i((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_mkdir_all(hsh_string a0) { return (int64_t)f_rt_abi_hsh_mkdir_all(hs::Str(a0)); }
extern "C" int64_t hsh_now_ms() { return (int64_t)f_rt_abi_hsh_now_ms(); }
extern "C" int64_t hsh_now_unix() { return (int64_t)f_rt_abi_hsh_now_unix(); }
extern "C" hsh_string hsh_os_home_dir() { return (hsh_string)f_rt_abi_hsh_os_home_dir().p; }
extern "C" int64_t hsh_os_is_root() { return (int64_t)f_rt_abi_hsh_os_is_root(); }
extern "C" hsh_string hsh_os_temp_dir() { return (hsh_string)f_rt_abi_hsh_os_temp_dir().p; }
extern "C" void hsh_panic(hsh_string a0) { f_rt_abi_hsh_panic(hs::Str(a0)); }
extern "C" int64_t hsh_parse_int_opt(hsh_string a0) { return (int64_t)f_rt_abi_hsh_parse_int_opt(hs::Str(a0)); }
extern "C" hsh_string hsh_path_extension(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_path_extension(hs::Str(a0)).p; }
extern "C" hsh_string hsh_path_filename(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_path_filename(hs::Str(a0)).p; }
extern "C" int64_t hsh_path_is_absolute(hsh_string a0) { return (int64_t)f_rt_abi_hsh_path_is_absolute(hs::Str(a0)); }
extern "C" hsh_string hsh_path_join(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_path_join(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_path_normalize(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_path_normalize(hs::Str(a0)).p; }
extern "C" hsh_string hsh_path_parent(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_path_parent(hs::Str(a0)).p; }
extern "C" hsh_string hsh_path_stem(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_path_stem(hs::Str(a0)).p; }
extern "C" hsh_string hsh_path_with_extension(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_path_with_extension(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_platform() { return (hsh_string)f_rt_abi_hsh_platform().p; }
extern "C" int64_t hsh_posix_close(int64_t a0) { return (int64_t)f_rt_abi_hsh_posix_close((int64_t)a0); }
extern "C" int64_t hsh_posix_errno() { return (int64_t)f_rt_abi_hsh_posix_errno(); }
extern "C" int64_t hsh_posix_flock(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_posix_flock((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_posix_fsync(int64_t a0) { return (int64_t)f_rt_abi_hsh_posix_fsync((int64_t)a0); }
extern "C" int64_t hsh_posix_getpid() { return (int64_t)f_rt_abi_hsh_posix_getpid(); }
extern "C" int64_t hsh_posix_getppid() { return (int64_t)f_rt_abi_hsh_posix_getppid(); }
extern "C" int64_t hsh_posix_kill(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_posix_kill((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_posix_mkdir(hsh_string a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_posix_mkdir(hs::Str(a0), (int64_t)a1); }
extern "C" int64_t hsh_posix_open(hsh_string a0, int64_t a1, int64_t a2) { return (int64_t)f_rt_abi_hsh_posix_open(hs::Str(a0), (int64_t)a1, (int64_t)a2); }
extern "C" hsh_string hsh_posix_read(int64_t a0, int64_t a1) { return (hsh_string)f_rt_abi_hsh_posix_read((int64_t)a0, (int64_t)a1).p; }
extern "C" int64_t hsh_posix_rename(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_posix_rename(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_posix_stat_size(hsh_string a0) { return (int64_t)f_rt_abi_hsh_posix_stat_size(hs::Str(a0)); }
extern "C" hsh_string hsh_posix_strerror(int64_t a0) { return (hsh_string)f_rt_abi_hsh_posix_strerror((int64_t)a0).p; }
extern "C" int64_t hsh_posix_unlink(hsh_string a0) { return (int64_t)f_rt_abi_hsh_posix_unlink(hs::Str(a0)); }
extern "C" int64_t hsh_posix_write(int64_t a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_posix_write((int64_t)a0, hs::Str(a1)); }
extern "C" double hsh_pow(double a0, double a1) { return f_rt_abi_hsh_pow(a0, a1); }
extern "C" void hsh_print(hsh_string a0) { f_rt_abi_hsh_print(hs::Str(a0)); }
extern "C" void hsh_println(hsh_string a0) { f_rt_abi_hsh_println(hs::Str(a0)); }
extern "C" int64_t hsh_proc_id() { return (int64_t)f_rt_abi_hsh_proc_id(); }
extern "C" int64_t hsh_process_kill(int64_t a0) { return (int64_t)f_rt_abi_hsh_process_kill((int64_t)a0); }
extern "C" hsh_string hsh_process_run_args(hsh_string a0, HshArray * a1) { return (hsh_string)f_rt_abi_arrays_hsh_process_run_args(hs::Str(a0), (int64_t)(intptr_t)a1).p; }
extern "C" int64_t hsh_process_spawn(hsh_string a0) { return (int64_t)f_rt_abi_hsh_process_spawn(hs::Str(a0)); }
extern "C" hsh_string hsh_process_which(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_process_which(hs::Str(a0)).p; }
extern "C" void* hsh_ptr_add(void* a0, int64_t a1) { return (void*)(intptr_t)f_rt_abi_hsh_ptr_add((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_ptr_alloc_size(void* a0) { return (int64_t)f_rt_abi_hsh_ptr_alloc_size((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_ptr_compare(void* a0, void* a1, int64_t a2) { return (int64_t)f_rt_abi_hsh_ptr_compare((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_copy(void* a0, void* a1, int64_t a2) { f_rt_abi_hsh_ptr_copy((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_fill(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_ptr_fill((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" int64_t hsh_ptr_is_null(void* a0) { return (int64_t)f_rt_abi_hsh_ptr_is_null((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_ptr_read_checked(void* a0, int64_t a1, int64_t a2) { return (int64_t)f_rt_abi_hsh_ptr_read_checked((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" double hsh_ptr_read_f32(void* a0, int64_t a1) { return f_rt_abi_hsh_ptr_read_f32((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" double hsh_ptr_read_f64(void* a0, int64_t a1) { return f_rt_abi_hsh_ptr_read_f64((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_ptr_read_i16(void* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_ptr_read_i16((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_ptr_read_i32(void* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_ptr_read_i32((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_ptr_read_i64(void* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_ptr_read_i64((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_ptr_read_i8(void* a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_ptr_read_i8((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void* hsh_ptr_read_ptr(void* a0, int64_t a1) { return (void*)(intptr_t)f_rt_abi_hsh_ptr_read_ptr((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void hsh_ptr_write_checked(void* a0, int64_t a1, int64_t a2, int64_t a3) { f_rt_abi_hsh_ptr_write_checked((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2, (int64_t)a3); }
extern "C" void hsh_ptr_write_f32(void* a0, int64_t a1, double a2) { f_rt_abi_hsh_ptr_write_f32((int64_t)(intptr_t)a0, (int64_t)a1, a2); }
extern "C" void hsh_ptr_write_f64(void* a0, int64_t a1, double a2) { f_rt_abi_hsh_ptr_write_f64((int64_t)(intptr_t)a0, (int64_t)a1, a2); }
extern "C" void hsh_ptr_write_i16(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_ptr_write_i16((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_write_i32(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_ptr_write_i32((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_write_i64(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_ptr_write_i64((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_write_i8(void* a0, int64_t a1, int64_t a2) { f_rt_abi_hsh_ptr_write_i8((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" void hsh_ptr_write_ptr(void* a0, int64_t a1, void* a2) { f_rt_abi_hsh_ptr_write_ptr((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)(intptr_t)a2); }
extern "C" void hsh_ptr_zero(void* a0, int64_t a1) { f_rt_abi_hsh_ptr_zero((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" hsh_string hsh_py_eval(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_py_eval(hs::Str(a0)).p; }
extern "C" hsh_string hsh_py_repr(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_py_repr(hs::Str(a0)).p; }
extern "C" hsh_string hsh_random_hex(int64_t a0) { return (hsh_string)f_rt_abi_hsh_random_hex((int64_t)a0).p; }
extern "C" int64_t hsh_random_int(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_random_int((int64_t)a0, (int64_t)a1); }
extern "C" hsh_string hsh_random_string(int64_t a0) { return (hsh_string)f_rt_abi_hsh_random_string((int64_t)a0).p; }
extern "C" void* hsh_rc_alloc(uint64_t a0) { return (void*)(intptr_t)f_rt_abi_hsh_rc_alloc((int64_t)a0); }
extern "C" int64_t hsh_rc_count(void* a0) { return (int64_t)f_rt_abi_hsh_rc_count((int64_t)(intptr_t)a0); }
extern "C" void hsh_rc_release(void* a0) { f_rt_abi_hsh_rc_release((int64_t)(intptr_t)a0); }
extern "C" void hsh_rc_retain(void* a0) { f_rt_abi_hsh_rc_retain((int64_t)(intptr_t)a0); }
extern "C" hsh_string hsh_read_file(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_read_file(hs::Str(a0)).p; }
extern "C" char* hsh_readline() { return (char*)f_rt_abi_hsh_readline().p; }
extern "C" hsh_string hsh_red_text(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_red_text(hs::Str(a0)).p; }
extern "C" HshArray* hsh_regex_captures(hsh_string a0, hsh_string a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_regex_captures(hs::Str(a0), hs::Str(a1)); }
extern "C" HshArray* hsh_regex_captures_all(hsh_string a0, hsh_string a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_regex_captures_all(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_regex_find(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_regex_find(hs::Str(a0), hs::Str(a1)).p; }
extern "C" HshArray* hsh_regex_find_all(hsh_string a0, hsh_string a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_regex_find_all(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_regex_match(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_regex_match(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_regex_replace(hsh_string a0, hsh_string a1, hsh_string a2) { return (hsh_string)f_rt_abi_hsh_regex_replace(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" HshArray* hsh_regex_split(hsh_string a0, hsh_string a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_regex_split(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_remove_dir_recursive(hsh_string a0) { return (int64_t)f_rt_abi_hsh_remove_dir_recursive(hs::Str(a0)); }
extern "C" int64_t hsh_remove_file(hsh_string a0) { return (int64_t)f_rt_abi_hsh_remove_file(hs::Str(a0)); }
extern "C" int64_t hsh_rename(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_rename(hs::Str(a0), hs::Str(a1)); }
extern "C" double hsh_round(double a0) { return f_rt_abi_hsh_round(a0); }
extern "C" int64_t hsh_run_cmd_exec(hsh_string a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_run_cmd_exec(hs::Str(a0), (int64_t)a1); }
extern "C" hsh_string hsh_run_cmd_last_stderr() { return (hsh_string)f_rt_abi_hsh_run_cmd_last_stderr().p; }
extern "C" hsh_string hsh_run_cmd_last_stdout() { return (hsh_string)f_rt_abi_hsh_run_cmd_last_stdout().p; }
extern "C" int64_t hsh_scan_port_net(const char * a0, int64_t a1, int64_t a2) { return (int64_t)f_rt_abi_hsh_scan_port_net(hs::Str(a0), (int64_t)a1, (int64_t)a2); }
extern "C" int64_t hsh_setenv(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_setenv(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_shell(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_shell(hs::Str(a0)).p; }
extern "C" hsh_string hsh_shell_escape(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_shell_escape(hs::Str(a0)).p; }
extern "C" double hsh_sin(double a0) { return f_rt_abi_hsh_sin(a0); }
extern "C" void hsh_sleep_ms(int64_t a0) { f_rt_abi_hsh_sleep_ms((int64_t)a0); }
extern "C" HshArray* hsh_sort_by(HshArray* a0, HshCmpFn a1) { return (HshArray*)(intptr_t)f_rt_abi_indirect_hsh_sort_by((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" HshArray* hsh_sort_ints(HshArray* a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_sort_ints((int64_t)(intptr_t)a0); }
extern "C" HshArray* hsh_sort_strings(HshArray * a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_sort_strings((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_sqlite_begin(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sqlite_begin(hs::Str(a0)); }
extern "C" void hsh_sqlite_close(hsh_string a0) { f_rt_abi_hsh_sqlite_close(hs::Str(a0)); }
extern "C" int64_t hsh_sqlite_commit(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sqlite_commit(hs::Str(a0)); }
extern "C" int64_t hsh_sqlite_exec(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_sqlite_exec(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_sqlite_exec_params(hsh_string a0, hsh_string a1, HshArray* a2) { return (int64_t)f_rt_abi_hsh_sqlite_exec_params(hs::Str(a0), hs::Str(a1), (int64_t)(intptr_t)a2); }
extern "C" hsh_string hsh_sqlite_open(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_sqlite_open(hs::Str(a0)).p; }
extern "C" int64_t hsh_sqlite_ping(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sqlite_ping(hs::Str(a0)); }
extern "C" HshArray* hsh_sqlite_query(hsh_string a0, hsh_string a1) { return (HshArray*)(intptr_t)f_rt_abi_hsh_sqlite_query(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_sqlite_query_bind1(hsh_string a0, hsh_string a1, hsh_string a2) { return (hsh_string)f_rt_abi_hsh_sqlite_query_bind1(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" hsh_string hsh_sqlite_query_bind2(hsh_string a0, hsh_string a1, hsh_string a2, hsh_string a3) { return (hsh_string)f_rt_abi_hsh_sqlite_query_bind2(hs::Str(a0), hs::Str(a1), hs::Str(a2), hs::Str(a3)).p; }
extern "C" hsh_string hsh_sqlite_query_bind3(hsh_string a0, hsh_string a1, hsh_string a2, hsh_string a3, hsh_string a4) { return (hsh_string)f_rt_abi_hsh_sqlite_query_bind3(hs::Str(a0), hs::Str(a1), hs::Str(a2), hs::Str(a3), hs::Str(a4)).p; }
extern "C" HshArray* hsh_sqlite_query_params(hsh_string a0, hsh_string a1, HshArray* a2) { return (HshArray*)(intptr_t)f_rt_abi_hsh_sqlite_query_params(hs::Str(a0), hs::Str(a1), (int64_t)(intptr_t)a2); }
extern "C" int64_t hsh_sqlite_rollback(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sqlite_rollback(hs::Str(a0)); }
extern "C" double hsh_sqrt(double a0) { return f_rt_abi_hsh_sqrt(a0); }
extern "C" int64_t hsh_starts_with(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_starts_with(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_str_contains(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_str_contains(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_str_eq(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_str_eq(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_str_index_of(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_str_index_of(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_str_lt(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_str_lt(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_str_replace(hsh_string a0, hsh_string a1, hsh_string a2) { return (hsh_string)f_rt_abi_hsh_str_replace(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" int64_t hsh_str_split_count(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_str_split_count(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_str_split_part(hsh_string a0, hsh_string a1, int64_t a2) { return (hsh_string)f_rt_abi_hsh_str_split_part(hs::Str(a0), hs::Str(a1), (int64_t)a2).p; }
extern "C" HshArray* hsh_str_split_whitespace(hsh_string a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_str_split_whitespace(hs::Str(a0)); }
extern "C" int64_t hsh_str_to_char_code(hsh_string a0) { return (int64_t)f_rt_abi_hsh_str_to_char_code(hs::Str(a0)); }
extern "C" int64_t hsh_str_to_int(hsh_string a0) { return (int64_t)f_rt_abi_hsh_str_to_int(hs::Str(a0)); }
extern "C" char* hsh_strcat(hsh_string a0, hsh_string a1) { return (char*)f_rt_abi_hsh_strcat(hs::Str(a0), hs::Str(a1)).p; }
extern "C" const char* hsh_string_at(const char * a0, int64_t a1) { return (const char*)f_rt_abi_hsh_string_at(hs::Str(a0), (int64_t)a1).p; }
extern "C" HshArray* hsh_string_chars(const char * a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_string_chars(hs::Str(a0)); }
extern "C" int64_t hsh_string_contains(const char * a0, const char * a1) { return (int64_t)f_rt_abi_hsh_string_contains(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_string_ends_with(const char * a0, const char * a1) { return (int64_t)f_rt_abi_hsh_string_ends_with(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_string_find(const char * a0, const char * a1) { return (int64_t)f_rt_abi_hsh_string_find(hs::Str(a0), hs::Str(a1)); }
extern "C" void hsh_string_free(hsh_string a0) { f_rt_abi_hsh_string_free(hs::Str(a0)); }
extern "C" int64_t hsh_string_len(const char * a0) { return (int64_t)f_rt_abi_hsh_string_len(hs::Str(a0)); }
extern "C" const char* hsh_string_lower(const char * a0) { return (const char*)f_rt_abi_hsh_string_lower(hs::Str(a0)).p; }
extern "C" const char* hsh_string_pad_right(const char * a0, int64_t a1) { return (const char*)f_rt_abi_hsh_string_pad_right(hs::Str(a0), (int64_t)a1).p; }
extern "C" const char* hsh_string_repeat(const char * a0, int64_t a1) { return (const char*)f_rt_abi_hsh_string_repeat(hs::Str(a0), (int64_t)a1).p; }
extern "C" const char* hsh_string_replace(const char * a0, const char * a1, const char * a2) { return (const char*)f_rt_abi_hsh_string_replace(hs::Str(a0), hs::Str(a1), hs::Str(a2)).p; }
extern "C" int64_t hsh_string_rfind(const char * a0, const char * a1) { return (int64_t)f_rt_abi_hsh_string_rfind(hs::Str(a0), hs::Str(a1)); }
extern "C" const char* hsh_string_slice(const char * a0, int64_t a1, int64_t a2) { return (const char*)f_rt_abi_hsh_string_slice(hs::Str(a0), (int64_t)a1, (int64_t)a2).p; }
extern "C" HshArray* hsh_string_split(const char * a0, const char * a1) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_string_split(hs::Str(a0), hs::Str(a1)); }
extern "C" int64_t hsh_string_starts_with(const char * a0, const char * a1) { return (int64_t)f_rt_abi_hsh_string_starts_with(hs::Str(a0), hs::Str(a1)); }
extern "C" HshArray* hsh_string_to_bytes(const char * a0) { return (HshArray*)(intptr_t)f_rt_abi_arrays_hsh_string_to_bytes(hs::Str(a0)); }
extern "C" const char* hsh_string_trim(const char * a0) { return (const char*)f_rt_abi_hsh_string_trim(hs::Str(a0)).p; }
extern "C" const char* hsh_string_trim_right(const char * a0) { return (const char*)f_rt_abi_hsh_string_trim_right(hs::Str(a0)).p; }
extern "C" const char* hsh_string_upper(const char * a0) { return (const char*)f_rt_abi_hsh_string_upper(hs::Str(a0)).p; }
extern "C" int64_t hsh_strlen(hsh_string a0) { return (int64_t)f_rt_abi_hsh_strlen(hs::Str(a0)); }
extern "C" void hsh_struct_free(void* a0) { f_rt_abi_hsh_struct_free((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_struct_get(int64_t * a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_struct_get((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t* hsh_struct_new(int64_t a0) { return (int64_t*)(intptr_t)f_rt_abi_hsh_struct_new((int64_t)a0); }
extern "C" int64_t* hsh_struct_set(int64_t * a0, int64_t a1, int64_t a2) { return (int64_t*)(intptr_t)f_rt_abi_hsh_struct_set((int64_t)(intptr_t)a0, (int64_t)a1, (int64_t)a2); }
extern "C" hsh_string hsh_substr(hsh_string a0, int64_t a1, int64_t a2) { return (hsh_string)f_rt_abi_hsh_substr(hs::Str(a0), (int64_t)a1, (int64_t)a2).p; }
extern "C" int64_t hsh_sys_cpu_count() { return (int64_t)f_rt_abi_hsh_sys_cpu_count(); }
extern "C" int64_t hsh_sys_disk_free(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sys_disk_free(hs::Str(a0)); }
extern "C" int64_t hsh_sys_disk_total(hsh_string a0) { return (int64_t)f_rt_abi_hsh_sys_disk_total(hs::Str(a0)); }
extern "C" int64_t hsh_sys_get_gid() { return (int64_t)f_rt_abi_hsh_sys_get_gid(); }
extern "C" int64_t hsh_sys_get_ppid() { return (int64_t)f_rt_abi_hsh_sys_get_ppid(); }
extern "C" int64_t hsh_sys_get_uid() { return (int64_t)f_rt_abi_hsh_sys_get_uid(); }
extern "C" int64_t hsh_sys_is_64bit() { return (int64_t)f_rt_abi_hsh_sys_is_64bit(); }
extern "C" int64_t hsh_sys_is_little_endian() { return (int64_t)f_rt_abi_hsh_sys_is_little_endian(); }
extern "C" hsh_string hsh_sys_kernel_version() { return (hsh_string)f_rt_abi_hsh_sys_kernel_version().p; }
extern "C" double hsh_sys_load_avg() { return f_rt_abi_hsh_sys_load_avg(); }
extern "C" hsh_string hsh_sys_machine() { return (hsh_string)f_rt_abi_hsh_sys_machine().p; }
extern "C" int64_t hsh_sys_memory_free() { return (int64_t)f_rt_abi_hsh_sys_memory_free(); }
extern "C" int64_t hsh_sys_memory_total() { return (int64_t)f_rt_abi_hsh_sys_memory_total(); }
extern "C" int64_t hsh_sys_page_size() { return (int64_t)f_rt_abi_hsh_sys_page_size(); }
extern "C" hsh_string hsh_sys_sysname() { return (hsh_string)f_rt_abi_hsh_sys_sysname().p; }
extern "C" int64_t hsh_sys_uptime() { return (int64_t)f_rt_abi_hsh_sys_uptime(); }
extern "C" double hsh_tan(double a0) { return f_rt_abi_hsh_tan(a0); }
extern "C" int64_t* hsh_task_join_all(void** a0, int a1) { return (int64_t*)(intptr_t)f_rt_abi_indirect_hsh_task_join_all((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" void* hsh_task_spawn(void* a0, void* a1) { return (void*)(intptr_t)f_rt_abi_indirect_hsh_task_spawn((int64_t)(intptr_t)a0, (int64_t)(intptr_t)a1); }
extern "C" void* hsh_task_spawn_shell(const char* a0) { return (void*)(intptr_t)f_rt_abi_indirect_hsh_task_spawn_shell(hs::Str(a0)); }
extern "C" int64_t hsh_task_wait(void* a0) { return (int64_t)f_rt_abi_indirect_hsh_task_wait((int64_t)(intptr_t)a0); }
extern "C" int64_t hsh_task_wait_timeout(void* a0, int64_t a1) { return (int64_t)f_rt_abi_indirect_hsh_task_wait_timeout((int64_t)(intptr_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_tcp_accept(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_tcp_accept((int64_t)a0, (int64_t)a1); }
extern "C" void hsh_tcp_close(int64_t a0) { f_rt_abi_hsh_tcp_close((int64_t)a0); }
extern "C" int64_t hsh_tcp_connect(hsh_string a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_tcp_connect(hs::Str(a0), (int64_t)a1); }
extern "C" int64_t hsh_tcp_listen(hsh_string a0, int64_t a1, int64_t a2) { return (int64_t)f_rt_abi_hsh_tcp_listen(hs::Str(a0), (int64_t)a1, (int64_t)a2); }
extern "C" int64_t hsh_tcp_local_port(int64_t a0) { return (int64_t)f_rt_abi_hsh_tcp_local_port((int64_t)a0); }
extern "C" hsh_string hsh_tcp_peer(int64_t a0) { return (hsh_string)f_rt_abi_hsh_tcp_peer((int64_t)a0).p; }
extern "C" hsh_string hsh_tcp_recv(int64_t a0, int64_t a1) { return (hsh_string)f_rt_abi_hsh_tcp_recv((int64_t)a0, (int64_t)a1).p; }
extern "C" hsh_string hsh_tcp_recv_ex(int64_t a0, int64_t a1) { return (hsh_string)f_rt_abi_hsh_tcp_recv_ex((int64_t)a0, (int64_t)a1).p; }
extern "C" int64_t hsh_tcp_send(int64_t a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_tcp_send((int64_t)a0, hs::Str(a1)); }
extern "C" int64_t hsh_tcp_set_timeout(int64_t a0, int64_t a1) { return (int64_t)f_rt_abi_hsh_tcp_set_timeout((int64_t)a0, (int64_t)a1); }
extern "C" int64_t hsh_tcp_status() { return (int64_t)f_rt_abi_hsh_tcp_status(); }
extern "C" int64_t hsh_term_height() { return (int64_t)f_rt_abi_hsh_term_height(); }
extern "C" int64_t hsh_term_is_tty() { return (int64_t)f_rt_abi_hsh_term_is_tty(); }
extern "C" int64_t hsh_term_width() { return (int64_t)f_rt_abi_hsh_term_width(); }
extern "C" int64_t hsh_test_fail(hsh_string a0) { return (int64_t)f_rt_abi_hsh_test_fail(hs::Str(a0)); }
extern "C" int64_t hsh_test_skip(hsh_string a0) { return (int64_t)f_rt_abi_hsh_test_skip(hs::Str(a0)); }
extern "C" double hsh_to_float(const char * a0) { return f_rt_abi_hsh_to_float(hs::Str(a0)); }
extern "C" int64_t hsh_to_int(const char * a0) { return (int64_t)f_rt_abi_hsh_to_int(hs::Str(a0)); }
extern "C" int64_t hsh_to_int_from_hex(const char * a0) { return (int64_t)f_rt_abi_hsh_to_int_from_hex(hs::Str(a0)); }
extern "C" hsh_string hsh_to_lower(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_to_lower(hs::Str(a0)).p; }
extern "C" hsh_string hsh_to_upper(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_to_upper(hs::Str(a0)).p; }
extern "C" hsh_string hsh_trim(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_trim(hs::Str(a0)).p; }
extern "C" hsh_string hsh_trim_end(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_trim_end(hs::Str(a0)).p; }
extern "C" hsh_string hsh_trim_start(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_trim_start(hs::Str(a0)).p; }
extern "C" hsh_string hsh_url_decode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_url_decode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_url_encode(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_url_encode(hs::Str(a0)).p; }
extern "C" hsh_string hsh_username() { return (hsh_string)f_rt_abi_hsh_username().p; }
extern "C" int64_t hsh_uuid_is_valid(hsh_string a0) { return (int64_t)f_rt_abi_hsh_uuid_is_valid(hs::Str(a0)); }
extern "C" hsh_string hsh_uuid_v4() { return (hsh_string)f_rt_abi_hsh_uuid_v4().p; }
extern "C" hsh_string hsh_uuid_v5(hsh_string a0, hsh_string a1) { return (hsh_string)f_rt_abi_hsh_uuid_v5(hs::Str(a0), hs::Str(a1)).p; }
extern "C" hsh_string hsh_val_to_str(int64_t a0) { return (hsh_string)f_rt_abi_hsh_val_to_str((int64_t)a0).p; }
extern "C" int64_t hsh_write_file(hsh_string a0, hsh_string a1) { return (int64_t)f_rt_abi_hsh_write_file(hs::Str(a0), hs::Str(a1)); }
extern "C" hsh_string hsh_yellow_text(hsh_string a0) { return (hsh_string)f_rt_abi_hsh_yellow_text(hs::Str(a0)).p; }
// process-wide argv storage: the generated main() sets _hsh_argc/_hsh_argv, hs::args() reads them
extern "C" { int _hsh_argc = 0; char **_hsh_argv = 0; }
#pragma GCC visibility pop
