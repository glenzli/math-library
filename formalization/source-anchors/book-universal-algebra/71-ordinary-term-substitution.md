# #h-dc0390d39a90b1a3 单排序项的一次代入与同态复合

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/04_free_term_algebras.md 第123–129行练习4.2及 books/universal-algebra/SOLUTIONS.md 第297–307行完整题解；固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-04b0ce36feee1b62（练习4.2：单排序项的一次代入与真实同态复合，不同于逐次替换）：对任意实际代数签名，变量集 X,Y、实际代数 A、代入 u:X→Term(Y) 及赋值 v:Y→A，若 w(x)=v̂(u(x))，则两真正语言同态 ŵ=v̂∘û。具体二元/常元签名及两个变量 x,y 中，u(x)=y⋆e，u(y)=x 时，实际一次代入 x⋆y 的结果为 (y⋆e)⋆x；先仅替换 x，再仅替换 y 的结果却为 (x⋆e)⋆x，两真实项不同。

证明：复用 @h-3933f0ac7c67ad53 的真正项代数结构、termEvaluationHom 和项同态由全部生成值唯一决定。对给定 u,v，实际同态 v̂.comp û 在每个变量项的值严格为 v̂(u(x))，与 ŵ 在同一变量处的实际值完全相同，故由真实项同态唯一性得实际 Hom 等式。再复用 @h-480d37c6f415787d 的真 Mathlib Term.subst 等于项赋值同态的结论，逐个真实项得 ŵ(t)=v̂(t.subst u)。此证明对原文非空项代数条件成立，并不需要更强条件；变量/目标宇宙任意。

具体例：复用 @h-f21931bce4d5a951 的实际仅一二元符号与一常量的语言、真实 joinTerm 和 zeroTerm 构造（此处将符号读作⋆、e，不预先赋予并半格规律），Bool 为两个变量标签，false 为 x、true 为 y。逐实际 Fin2、Fin0 输入证明 Mathlib 的真实一次代入作用于二元项恰是对子项各一次代入后重新组成项，常元项不变。定义 simultaneousMap 的实际两取值分别为 y⋆e 与 x。由真实代入=同态求值等式及二元项替换公式精确计算 û(x⋆y)=(y⋆e)⋆x。定义第一步 replaceOnlyX(x)=y⋆e、replaceOnlyX(y)=y，真实第一步结果为 (y⋆e)⋆y；定义第二步 replaceOnlyY(x)=x、replaceOnlyY(y)=x，真实第二步应用于第一步得到 (x⋆e)⋆x，此时第一步填入的项里的 y 也被改动。最后调用 Mathlib 的真正 Term.varFinset 对两个实际语法项计算支撑：变量 y 属于同时代入结果的有限变量集，但不属于逐次结果的有限变量集。若两个语法树相同，其变量集必同，矛盾，故真实项不同。完整匹配原题的同态等式、两个替换过程及语法不等，不将单排序具体题误计为已完成的多排序替换练习。
