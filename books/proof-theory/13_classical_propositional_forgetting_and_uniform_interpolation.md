# 第十三章　不再提到一个变量：经典命题逻辑的一致插值

设一份假设谈到 $p,q,r$，而想交给读者的结论只允许出现 $q,r$。删掉含 $p$ 的所有子式并不行，因为它们合起来仍会约束 $q,r$。经典二值逻辑里可以把 $p$ 的两个值都试过，把每个结果投影回剩下的字母。这样做出的公式不只适用于眼前一个结论：它记录了原假设能推出的一切不谈 $p$ 的结论。

## 13.1　两份真值询问得到两个不同的遗忘结果

沿用[第十二章](12_classical_multiple_succedent_proof_search.md)的经典命题语言。以 $\operatorname{Var}(A)$ 表示公式 $A$ 中出现的命题字母。设 $H$ 是一个有限的字母集合，对每个赋值 $\sigma:H\to\{0,1\}$，记 $A[\sigma]$ 为将 $H$ 中出现的字母同时换成 $\bot$ 或 $\top$ 的公式。定义
$$
D_H A=\bigvee_{\sigma:H\to\{0,1\}} A[\sigma],
\qquad
U_H A=\bigwedge_{\sigma:H\to\{0,1\}} A[\sigma].
\tag{13.1}
$$
若 $H=\varnothing$，仍有恰好一个赋值（空函数），所以两式都取原公式。记 $\nu\cup\sigma$ 为只在 $H$ 外定义的赋值 $\nu$ 与 $\sigma$ 的拼接。按公式构造归纳，$A[\sigma]$ 在 $\nu$ 下为真，恰当 $A$ 在 $\nu\cup\sigma$ 下为真：字母、常量处由定义给出，复合式由其真值函数保持这个对应。于是
$$
\begin{aligned}
\nu\models D_H A
&\iff \text{至少一种补全 }\nu\cup\sigma\text{ 使 }A\text{ 为真},\\
\nu\models U_H A
&\iff \text{所有补全 }\nu\cup\sigma\text{ 都使 }A\text{ 为真}.
\end{aligned}
\tag{13.2}
$$
两式均不再含 $H$ 中字母。比如 $A=(p\lor q)\land(\neg p\lor r)$，$p=0$ 时等价于 $q$，$p=1$ 时等价于 $r$。因此 $D_{\{p\}} A$ 等价于 $q\lor r$，$U_{\{p\}} A$ 等价于 $q\land r$。同一个被删掉的字母，从“至少一种取法”与“任意取法”这两个方向得到不同结果。

## 13.2　怎样精确说“最强的后果”与“最弱的前提”

用 $A\models B$ 表示任意使 $A$ 为真的赋值也使 $B$ 为真。若 $H$ 中没有字母在 $B$ 里出现，称 $B$ 为 **$H$-自由**公式，未在 $A$ 中出现的额外字母也允许。这里“最强”与“最弱”是按蕴涵比较，而不是按字数或联结词个数比较。

**定理 13.1（经典命题的一致插值，uniform interpolation）。** 对任意有限 $H$，有 $A\models D_H A$ 和 $U_H A\models A$。对任意 $H$-自由公式 $B$，进一步有
$$
A\models B\ \Longleftrightarrow\ D_H A\models B,\qquad
B\models A\ \Longleftrightarrow\ B\models U_H A .
\tag{13.3}
$$
故 $D_H A$ 是在所有 $H$-自由后果中最强的一个，$U_H A$ 是足以推出 $A$ 的所有 $H$-自由前提中最弱的一个。两者分别在经典等价意义下唯一。

**证明。** 任一全赋值使 $A$ 为真，限制到 $H$ 外，就有原来的取法作为存在补全，故 $D_H A$ 为真。若全赋值使 $U_H A$ 为真，取它在 $H$ 内原有的值作为一个补全，得 $A$ 为真。

若 $A\models B$ 且某个赋值使 $D_H A$ 为真，选一份使 $A$ 为真的 $H$ 内取值，在 $H$ 外保持原赋值。所得补全使 $B$ 为真，因为 $B$ 不依赖任何被改动的字母，原赋值也使 $B$ 为真。反方向由 $A\models D_H A$ 和记号的传递性。若 $B\models A$，任取使 $B$ 为真的赋值，再任意改动 $H$ 内的值，$B$ 依然为真，所以每份补全都使 $A$ 为真，得到 $U_H A$。反方向由 $U_H A\models A$。若另一个 $H$-自由公式也与所有后果（或前提）有同样关系，分别拿两个候选本身作这个任意的 $B$，就得到它们相互蕴涵，从而经典等价。

由判定真值的方式也可直接看出 $U_H A$ 与 $\neg D_H(\neg A)$ 等价：不是“有一种补全使 $A$ 为假”，便是“每种补全都使 $A$ 为真”。以上只用经典二值语义，没有把代换式当作直觉主义或模态系统里的一致插值算法。关于把这种两向规格用于其他逻辑的术语，可对照 [Mechanised Uniform Interpolation for Modal Logics，§2.2](https://link.springer.com/chapter/10.1007/978-3-031-63501-4_3)。

## 13.3　从共同字母处截出中间句子

**推论 13.2（经典命题 Craig 插值）。** 若 $A\Rightarrow B$ 在第十二章系统中有效，存在公式 $I$，使 $A\Rightarrow I$ 与 $I\Rightarrow B$ 都有无切证明，并且 $\operatorname{Var}(I)\subseteq\operatorname{Var}(A)\cap\operatorname{Var}(B)$。

**证明。** 选 $H=\operatorname{Var}(A)\setminus\operatorname{Var}(B)$，以 $I=D_H A$。所有只在 $A$ 中出现的字母都被替换，所以 $I$ 只可能使用共同字母。由定理 13.1，$A\models I$；因 $B$ 是 $H$-自由的，由 $A\models B$ 得 $I\models B$。两条相继式有效，再由定理 12.2 的搜索得到各自的无切树。这里所构造的是依赖 $A$ 与 $H$ 的公式；先给定它们之后，可以同时对所有 $H$-自由后果使用同一个 $I$，而不必针对某个特定 $B$ 再选公式，这就是“一致”的含义。

这个方法有一个明显的尺寸代价。若以语法树的节点数计大小，$H$ 有 $h$ 个字母，式 (13.1) 展开至多需要 $2^h$ 份不比 $A$ 大的替换结果，再加上 $2^h-1$ 个连接它们的析取或合取节点。它提供了一个确定可验的构造，并没有保证最小插值式，也没有断言本例中的指数上界是每个实例的下界。

## 习题

[查看本章题解](SOLUTIONS.md#第十三章)

<div data-mb-exercise="ch13-ex01">

**练习 13.1。** 令 $A=(p\land q)\lor(\neg p\land r)$，分别求忘掉 $\{p\}$ 后的 $D_{\{p\}}A$ 和 $U_{\{p\}}A$ 的简单等价式。给出 $A\Rightarrow q\lor r\lor s$ 的一个只含共同字母的插值式，并检验两边蕴涵。

</div>

<div data-mb-exercise="ch13-ex02">

**练习 13.2。** 证明对任意有限字母集合 $H,J$，$D_H(D_J A)$ 与 $D_{H\cup J}A$ 等价，$U$ 也有对应性质；不要求 $H,J$ 不交。然后取 $A=(p\to q)\land(q\to p)$，比较 $D_{\{p\}}(U_{\{q\}}A)$ 和 $U_{\{q\}}(D_{\{p\}}A)$ 的真值。

</div>

<div data-mb-exercise="ch13-ex03">

**练习 13.3。** 用 (13.2) 证明 $D_H$ 保持析取、$U_H$ 保持合取（都只要求经典等价）。再用一个字母及其否定，分别说明 $D_H$ 不必保持合取、$U_H$ 不必保持析取。

</div>

<div data-mb-exercise="ch13-ex04">

**练习 13.4。** 设 $A,B$ 没有共同字母且 $A\models B$。证明 $A$ 不可满足或者 $B$ 重言。分别在两种情形下写一个不含字母的插值式，并在二者都发生时比较可选的插值式。

</div>

<div data-mb-exercise="ch13-ex05">

**练习 13.5。** 取 $A=p\land q$、$B=p\lor q$。证明 $A$、$p$、$B$ 均可作 $A\Rightarrow B$ 的 Craig 插值式且互不等价。解释这是否反驳定理 13.1 的唯一性。

</div>
