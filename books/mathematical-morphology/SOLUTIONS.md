# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解。** 由定义 1.2，每个定位点 $p$ 盖住 $p$ 与 $p+2$，列号按模 8 计算。从 $0,2,5,6$ 出发，第二格分别是 $2,4,7,0$，所以
$$
\delta_B(A)=\{0,2,4,5,6,7\}.
$$
因为印迹包含定位点，腐蚀只须检查 $A$ 中的四格。这四个候选点的第二格中，2 和 0 在 $A$ 内，4 和 7 不在 $A$ 内。因此
$$
\varepsilon_B(A)=\{0,6\},
\qquad
\gamma_B(A)=\{0,2\}\cup\{6,0\}=\{0,2,6\}.
$$
错误的倒查把 $A$ 与其中各列号减去 2 所得的 $\{6,0,3,4\}$ 取并，得到 $\{0,2,3,4,5,6\}$。与正确结果比较，多判亮了 3，漏掉了 7。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解。** 两个充要条件都是 $0\in B$。若 $0\in B$，则每份印迹 $p+B$ 都含 $p$。所以每个 $p\in A$ 都会被自己的印迹盖到；而每个能把印迹完整放入 $A$ 的定位点，也必定属于 $A$。这按定义 1.2 给出两条所求包含。

对膨胀的必要性，取 $A=\{0\}$。此时 $\delta_B(A)=B$，若原点被保留，就有 $0\in B$。对腐蚀的必要性，取 $A=B$。因为 $0+B=B$，所以 $0\in\varepsilon_B(B)$。若 $\varepsilon_B(B)\subseteq B$，就有 $0\in B$。这个检验也适用于 $B=\varnothing$。

若 $B=\varnothing$，定义 1.2 给出 $\varepsilon_B(A)=G$，而 $\delta_B(G)=\varnothing$，故 $\gamma_B(A)=\varnothing$。若 $B=\{b\}$，则 $p\in\varepsilon_B(A)$ 当且仅当 $p+b\in A$，所以
$$
\varepsilon_B(A)=\{a-b:a\in A\}.
$$
再膨胀会把这些点各加回 $b$，由定义 1.6 得 $\gamma_B(A)=A$。两步合起来还原了所有亮格，尽管单独一步未必保留它们的位置。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解。** 对任意 $U\subseteq G$，由命题 1.4，
$$
\begin{aligned}
\delta_B(A\cup C)\subseteq U
&\Longleftrightarrow A\cup C\subseteq\varepsilon_B(U)\\
&\Longleftrightarrow A\subseteq\varepsilon_B(U)\ \text{且}\ C\subseteq\varepsilon_B(U)\\
&\Longleftrightarrow \delta_B(A)\cup\delta_B(C)\subseteq U.
\end{aligned}
$$
分别把 $U$ 取成 $\delta_B(A\cup C)$ 和 $\delta_B(A)\cup\delta_B(C)$，得到两个方向的包含，故第一式成立。

同样，对任意 $T\subseteq G$，
$$
\begin{aligned}
T\subseteq\varepsilon_B(A\cap C)
&\Longleftrightarrow \delta_B(T)\subseteq A\cap C\\
&\Longleftrightarrow \delta_B(T)\subseteq A\ \text{且}\ \delta_B(T)\subseteq C\\
&\Longleftrightarrow T\subseteq\varepsilon_B(A)\cap\varepsilon_B(C).
\end{aligned}
$$
分别取 $T=\varepsilon_B(A\cap C)$ 和 $T=\varepsilon_B(A)\cap\varepsilon_B(C)$，得到互相包含，故第二式也成立。

反例取 $1\times 4$ 周期网格，用列号表示位置，令 $B=\{0,1\}$、$A=\{0\}$、$C=\{1\}$。按定义 1.2，
$$
\delta_B(A\cap C)=\varnothing,
\qquad
\delta_B(A)\cap\delta_B(C)=\{0,1\}\cap\{1,2\}=\{1\}.
$$
没有一份两格印迹能完整放入 $A$ 或 $C$，所以 $\varepsilon_B(A)\cup\varepsilon_B(C)=\varnothing$。但从 0 出发的印迹是 $\{0,1\}=A\cup C$，因此 $0\in\varepsilon_B(A\cup C)$。两条换过并、交的等式都失败。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解。** 若 $\gamma_B(A)=A$，取 $T=\varepsilon_B(A)$，定义 1.6 直接给出 $A=\delta_B(T)$。反之，若 $A=\delta_B(T)$，命题 1.5 的第一条给出 $T\subseteq\varepsilon_B(A)$。再用命题 1.4 中膨胀的单调性，得到
$$
A=\delta_B(T)\subseteq\delta_B(\varepsilon_B(A))=\gamma_B(A).
$$
由命题 1.7 的不扩张性，$\gamma_B(A)\subseteq A$，故 $\gamma_B(A)=A$。

最后，命题 1.7 的不扩张性和幂等性说明，$\gamma_B(A)$ 本身就是一个包含于 $A$ 且开运算后不变的集合。若另一个集合 $C$ 也满足这两个条件，则由同一命题的单调性，
$$
C=\gamma_B(C)\subseteq\gamma_B(A).
$$
因此 $\gamma_B(A)$ 包含每一个候选集合，正是所求的最大集合。若 $B=\varnothing$，只有空集能写成 $\delta_B(T)$，此时最大集合也是空集，并无例外。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解。** 记 $T=\varepsilon_S^0(Y)$。按定义 1.9，每个 $p\in T$ 都满足 $p+S\subseteq Y\subseteq W$。所以对这些定位点，裁剪没有删去任何格，且
$$
H(Y)=\bigcup_{p\in T}(p+S)\subseteq Y.
$$
对每个 $p\in T$，其完整印迹 $p+S$ 都已并入 $H(Y)$，故 $p\in\varepsilon_S^0(H(Y))$。反过来，若 $p\in\varepsilon_S^0(H(Y))$，就有 $p+S\subseteq H(Y)\subseteq Y$，故 $p\in T$。这证明两次选出的定位点集合相同，即 $\varepsilon_S^0(H(Y))=T$。从同一定位点集合做裁剪膨胀，得到
$$
H(H(Y))=\delta_S^{\mathrm{c}}(T)=H(Y).
$$
这里起作用的是：第一遍被选中的印迹都完整地留在结果里。证明没有要求裁剪膨胀与补背景腐蚀满足伴随式。

</div>
