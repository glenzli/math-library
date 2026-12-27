# #h-4dd150d9b15a6ae4 Mal’cev 判据、同余置换与模格

教材来源：Git 修订 457384ef04f2ba8d3c53d2bca41b842f3acf3976 的 books/universal-algebra/06_congruence_lattices_and_malcev_terms.md 第23–40行命题6.2及定义，第42–48行推论6.3，第54–79行定理6.4与 Mal’cev 项定义。

命题 #h-e4061d5ba5f20029（可置换等价于两步给出并）：对真实两个同余 $\alpha,\beta$ 定义关系复合 $a(\alpha\circ\beta)c$ 当且仅当存在实际中间元素 $b$ 满足 $a\alpha b$ 且 $b\beta c$，次序与 Mathlib 的 Relation.Comp 一致。则
$$
\alpha\circ\beta=\beta\circ\alpha\quad\Longleftrightarrow\quad
\alpha\circ\beta=\alpha\vee\beta .
$$
在可置换情形，复合关系本身是实际同余。

证明：复用 Mathlib 的真实 Setoid 格及实际关系复合。若可置换，复合反身（中间元取端点），对称（将两段反转并用可置换性换回原顺序）；对于连续两复合链 $a\alpha u\beta b\alpha v\beta c$，其中 $u\beta b\alpha v$ 由可置换性可改成 $u\alpha w\beta v$，再分别用原两条等价关系的传递性得 $a\alpha w\beta c$，故复合传递。由这三个性质构造真实 Setoid。它包含 $\alpha,\beta$（另一段取反身）；而每条复合链属于真实并，因为并包含两条原关系且传递。所以复合 Setoid 正好等于真实并。这里等价关系层面的结论无需基本运算假设。若 $\alpha,\beta$ 是与固定语言全部基本运算相容的真正同余，从每一对复合输入中实际选中间元，应用基本运算到整个中间元组；运算结果因 $\alpha,\beta$ 的相容性分别与两端结果相关，故复合也相容（零元情形自然纳入）。因而它确实是在 @h-5a5717608783d8a5 中构造的相容 Setoid 同余格中的同余，而非只是一条等价关系。

反过来若复合等于实际并，则其对称性意味着：若 $a\alpha b\beta c$，由并中反向 $c,a$ 又可取 $c\alpha d\beta a$，再反转得 $a\beta d\alpha c$。另一方向，对 $a\beta b\alpha c$ 先反转这条链得到 $c\alpha b\beta a$，由复合等于并和并对称性得 $(a,c)$ 在复合中。故两个真实复合关系双向包含、逐点相等。

推论 #h-bf4b97307cd30a4d（可置换推出同余模格）：若实际代数的任两条同余均可置换，则给定真实同余 $\alpha,\beta,\gamma$ 且 $\alpha\le\gamma$，有
$$
\alpha\vee(\beta\wedge\gamma)=(\alpha\vee\beta)\wedge\gamma.
$$
因此该代数的真实同余格为模格。

证明：左边的两个并项都包含于 $\alpha\vee\beta$ 且包含于 $\gamma$，由格一般次序事实得左边包含于右边。反向取 $(a,c)$ 属于右边，使用 @h-e4061d5ba5f20029 的真实两步成员判据，在 $\alpha\vee\beta$ 中实际选取 $b$ 使 $a\alpha b\beta c$。又因 $a\gamma c$ 及 $\alpha\le\gamma$，用 $\gamma$ 的对称传递性得 $b\gamma c$；因此 $a\alpha b(\beta\wedge\gamma)c$，该复合链属于 $\alpha\vee(\beta\wedge\gamma)$。从而实际 Setoid 两边相等。在 @h-5a5717608783d8a5 已构造的真正相容 Setoid 子类型格上，由此等式给出 Mathlib 实际 IsModularLattice 见证。代码中的关系等式甚至只用到 $\alpha,\beta$ 可置换、$\gamma$ 为等价关系这一更弱假设，并没有声称模格分配。

定理 #h-02ffb2e54dba7e80（Mal’cev 判据，完整双向）：对任意固定有限元运算签名的非空代数等式类 $\mathcal V$，每个成员的每两条同余都可置换，当且仅当存在同一原签名三元语法项 $p$，在每个成员的实际解释中满足
$$
p(x,y,y)=x,\qquad p(x,x,y)=y.
$$

证明：设有这种统一原语法项。任取实际代数及同余 $\alpha,\beta$，若 $a\alpha b\beta c$，令真实元素 $d=p(a,b,c)$。由 @h-5a5717608783d8a5 的真实项求值与任一同余相容结论，只有第三变量替换、且 $b\beta c$，故 $d\beta p(a,c,c)=a$；只有第一变量替换且 $a\alpha b$，故 $d\alpha p(b,b,c)=c$。由 $\beta$ 的对称性得 $a\beta d\alpha c$。这给出真实复合的一方向包含；交换 $\alpha,\beta$ 得另一个方向，正好等于 @h-e4061d5ba5f20029 中的置换关系定义。统一项对每个模型都满足两恒等式，因此各真实模型的所有同余都置换（用 @h-bf4b97307cd30a4d 的实际两两可置换谓词表述这一结论）。

反向设等式类的所有非空实际模型都具有两两同余置换性。直接复用 @h-b4027cc187e46f9a 已构造并证明位于该等式类的真实三生成元相对自由代数 $F$，生成元 $X,Y,Z$，以及自由评价映射的实际保基本运算性、唯一延拓与核同余。取真实主同余 $\alpha=\operatorname{Cg}(X,Y)$ 和 $\beta=\operatorname{Cg}(Y,Z)$，它们确实相容、包含给定生成对且是含生成对的最小同余。由 $X\alpha Y\beta Z$ 和实际自由模型 $F$ 的假定置换性，取真实中间自由元素 $w$ 满足 $X\beta w\alpha Z$。由于 $F$ 是原语法项的实际商，取真实代表 $p=w.\mathrm{out}$，并由 Quotient.out_eq 严格核对它的商类确实为 $w$。此语法项在选取任何具体模型和元素之前已经确定。

任取 $\mathcal V$ 中实际模型 $\mathbf B$ 及 $a,b\in B$。自由评价赋值 $(X,Y,Z)=(a,b,b)$ 的函数核是实际同余，因 $Y,Z$ 有相同像，核包含主同余 $\beta$；由 $X\beta w$，得到 $a=p(a,b,b)$。再取赋值 $(a,a,b)$，核包含主同余 $\alpha$；由 $w\alpha Z$，得到 $p(a,a,b)=b$。所有实际模型和元素任意，故同一个原签名真实项 $p$ 在整个等式类满足两恒等式。与前向合并，得到完整双向判据。自由模型及任意模型的存在量化均采用同一任意固定含语言项的集合宇宙（与前一页实际自由代数构造一致），非空条件明确保留，无有限性附加条件。

本模块完整覆盖命题6.2、推论6.3和定理6.4；未计入后续群或模的例子、命题6.5的商拼接，亦不声称本模块重新完整证明任意族的完全格命题6.1。
