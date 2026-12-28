# #h-fc9064eb34c8cfd0 商结构存在、唯一性及自然满同态的同余判据

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/02_congruences_and_quotients.md 第66–77行命题2.5；固定源、独立严审树084d74a79e7e64dd80d77ee0eb3a00630ffeca20、HEAD/当前全文及对象块字节相同。

命题 #h-50af32366ce1eba3（命题2.5：实际商结构存在、唯一性与自然满同态）：设 L 为任意有限元代数签名（无关系符号），A 为真实 L.Structure，r 为任意等价关系 Setoid A。则在实际等价类 Quotient r 上存在 L.Structure S 使自然投影 mk_r:A→Quotient r 成为语言 Hom，当且仅当 r 是实际语言同余；若成立，该 S 唯一，由全部基本运算代表元公式唯一决定，且自然语言同态满射。

证明：直接复用 @h-eaccc62f80d3dcc0 的 canonical languageQuotientStructure（由真实代表元操作构造）、同余时的逐代表元运算公式及真正 languageQuotientProjection。独立定义 QuotientOperationLaw(r,S)，要求任意实际元数 n 的函数符号在任意一组 mk_r(x_i) 上的运算等于 mk_r(f(x_i))；另定义 NaturalProjectionHom(r,S)，其存在见证为真实语言 Hom h:A→Quotient r，且每个 h(x)=mk_r x，保持的是实际结构 S 的运算。若有该同态，其 map_fun' 等式代入自然投影式得上述精确公式。反之若公式成立，以 Quotient.mk r 为实际 Hom 的函数，其保全部元数运算由公式的对称式给出，代数语言没有关系条件，故公式与自然投影 Hom 存在等价。

由公式推同余的必要性：任取原来基本运算任意逐坐标 r-相关的两组输入，Quotient.sound 给同一实际商输入元组；任意 S 上的同一函数给相同商输出，利用代表元公式及 Quotient.exact 得原结果 r-相关。与 r.iseqv 合即真 IsLanguageCongruence。反向直接用既有真商投影与结构存在，得到 ∃ S 与同余的双向定理，不将任意取代表而造出的表误认为商结构成立。任意满足公式的两个候选实际结构 S,T，其任意商元组都有代表元组（逐个 Quotient.out），于是两边运算均由同一代表元公式决定而严格等值。对所有函数符号及元数外延，函数解释相等；关系符号族为空使关系解释也相等；从而整个实际 Language.Structure 严格相等。存在与唯一性组合成源命题确切 ∃! S 当且仅当真实同余。最后任意这样的自然 Hom 在所有商类上有实际代表元原像，故满射；其中零元公式自动覆盖。完整匹配原定理（含必要性、充分性、整个结构唯一和满射），不重写既有真商运算实现。
