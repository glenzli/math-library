# #h-4f8f1dd52b03b55f 整数项代数的求值同态与满射

教材来源：固定 Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/04_free_term_algebras.md 第117–121行练习4.1及 books/universal-algebra/SOLUTIONS.md 第285–295行完整配对题解。固定源、独立严审树、当前源全文及配对块字节相同。

命题 #h-e70c15485adc608b（练习4.1：实际整数代数求值同态的值、非单射性、满射性）：签名恰有零元符号 e、一元符号 s、二元符号⋆；整数载体上解释为 0、n↦n+1、(a,b)↦a−b。变量 x,y 分别取 −1,2。赋值诱导的项代数同态将 s(x⋆e)⋆y 送至 −2，并且这个同态不单射而满射。

证明：构造真的 FirstOrder.Language，函数符号族按其元数恰为上述三个符号，所有关系符号集均空；IntegerStructure 在 ℤ 上给出上述三个实际运算。两个变量用 Bool 标记，eTerm、sTerm、starTerm 用 Mathlib 的实际 Language.Term 函数项构造，非将项先等价为整数。复用 @h-3933f0ac7c67ad53 的真实项代数结构及 termEvaluationHom，得到 evaluation；三个基本运算的同态求值等式及 x,y 的值由定义计算。代入并化简给出所求长项取值 −2。

eTerm 与 sTerm xTerm 的语法树不同，实际 Term.varFinset 在前者不含 x、后者含 x；但两者求值均为 0，所以 evaluation 不单射。定义 successorTerm(n) 为 n 次应用 s 于 e 的真实项。对 n 归纳，使用 s 的真实求值等式得 evaluation(successorTerm(n))=n。又 evaluation(starTerm eTerm (successorTerm(n)))=−n。任取整数，由 Int.ofNat 与 Int.negSucc 两构造子分情形，正/零和负值分别由上述具体项给出原像。因此 evaluation 对全 ℤ 满射，非仅有限测试、亦无额外生成或可判定性假设。完整匹配题干及三项结论。
