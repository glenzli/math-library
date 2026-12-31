# Eisenstein整数3+2ω的素元例

- 原书 books/classical-number-theory/27_eisenstein_integer_euclidean_norm_and_prime_classes.md 131–135 ch27-ex05；原配答 SOLUTIONS.md 1512–1522。
- 固定 revision 83557766cc91383beb8d514e1de88083b5494b33；精确 SHA 见 JSONL。
- 实际 Eisenstein 整数乘法矩阵 [[3,-2],[2,1]]、行列式/范数/实际理想商基数 7。实际代数评价 ω↦2 到 ZMod 7 与整除等价给 Prime；共轭积7，评价区分共轭元素、证明不相伴。独立于一般UFD或分类，未冒认此二者。
- Lean 4.29.1 / Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6。依赖 EisensteinPrincipalIndex.lean 2e0b539765d022b9bde427bc5bac741197291a81a389671ba1f8f25f3058bd78 / olean e9d30e40442a874d516493ec9a5e1da25e00f73378b90c3d93333f69fa8e9bdf；EisensteinUnitsExample.lean 00ccb7cb102a8f680bfc5c0b828fc590028bb4450dc733a7423443e873a782ff / olean 82aca681a6b63fe72ccdfa241c0b6fe1e279363d2a36f1cf30e87068351308ac。
- 严格单目标、源索引及独立标准公理回放。
