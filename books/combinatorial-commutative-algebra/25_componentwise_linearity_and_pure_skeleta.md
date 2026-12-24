# 第二十五章　不同维数的面，能否各自给出线性分解

上一章的线性分解判据要求整张复形只有一个面维数可以当顶层。如果一张三角面旁还接着一条单独的边，便会同时出现两种次数的生成元，整张表不可能落在一条线上。但每个次数对应的生成部分仍可能各自有线性分解。要检验这一点，自然会先只取平方自由单项式：它们正好与某个固定大小的面互补。本章证明这种简化确实不会漏掉带幂生成元，再看哪一层的纯骨架决定失败。

## 25.1　选定次数，保留两种生成部分

对正次数生成的单项式理想 $I\subset S$ 与整数 $r\ge1$，令 $I_{\langle r\rangle}$ 为由其所有 $r$ 次单项式生成的理想，$I_{[r]}$ 只用其中的平方自由单项式。若每个 $I_{\langle r\rangle}$ 都是 $r$-线性的，称 $I$ **逐次线性**。零理想视为线性条件自动满足。第二个构造不是取 $I$ 的多分次向量子空间，而是由指定单项式在 $S$ 内重新生成理想。

**引理 25.1（平方自由切片）。** 对任意单项式理想 $A$，令 $A_{\mathrm{sf}}$ 由 $A$ 中所有平方自由单项式生成。包含 $A_{\mathrm{sf}}\to A$ 在 $\operatorname{Tor}_i^S(-,\mathbb k)$ 上对平方自由多次数给同构，并在全部多次数上给单射。若 $A$ 是 $r$-线性的，$A_{\mathrm{sf}}$ 亦然。

**证明。** 在固定平方自由多次数 $W$，Koszul 复形的一项是取外幂标签 $U\subseteq W$，配上单项式 $x_{W\setminus U}$ 的系数。这是平方自由单项式，属于 $A$ 恰当且仅当属于 $A_{\mathrm{sf}}$，所以两份链复形以及微分逐项相同。在非平方自由多次数上，$A_{\mathrm{sf}}$ 的 $\operatorname{Tor}$ 为零，因为其平方自由极小生成元的最小公倍式仍是平方自由，[Taylor 分解](06_taylor_resolution_and_multigraded_cancellations.md)中没有这种移位。由此得全部单射。若 $A$ 由 $r$ 次生成，一个平方自由单项式的生成元因子也必是平方自由；故 $A_{\mathrm{sf}}$ 同样由 $r$ 次生成（或是零），再用刚证的同构读出其线性。$\square$

**引理 25.2。** 若 $A$ 由 $r$ 次生成且有 $r$-线性分解，则 $\mathfrak m A$ 有 $(r+1)$-线性分解。

**证明。** $A/\mathfrak m A$ 是放在次数 $r$ 的若干份剩余域 $\mathbb k$，故其第 $i+1$ 步 $\operatorname{Tor}$ 仅在总次数 $r+i+1$，而 $A$ 自己的第 $i$ 步仅在 $r+i$。取 $\mathfrak m A\to A\to A/\mathfrak m A$ 的长正合列，知 $\mathfrak m A$ 第 $i$ 步没有其他次数。又它的 Koszul 第 $i$ 步从总次数 $r+1+i$ 开始（系数的最小次数为 $r+1$），排除 $r+i$，得所求。零模时无须另论。$\square$

## 25.2　逐次线性为什么只需检查平方自由部分

**定理 25.3。** 若 $I$ 由平方自由单项式生成，则 $I$ 逐次线性当且仅当每个 $I_{[r]}$ 都是 $r$-线性的。

**证明。** 必要性直接由引理 25.1，因为 $(I_{\langle r\rangle})_{\mathrm{sf}}=I_{[r]}$。充分性从 $I_{\langle0\rangle}=0$ 开始归纳。假设 $I_{\langle r-1\rangle}$ 已是 $(r-1)$-线性的，取 $A=\mathfrak m I_{\langle r-1\rangle}$、$B=I_{[r]}$。任何非平方自由的 $r$ 次单项式属于 $I$ 时，必可从一项重复的变量上去掉一次幂，保留支撑，仍属于 $I$。因此
$$
A+B=I_{\langle r\rangle},\qquad A\cap B=A_{\mathrm{sf}}.
\tag{25.1}
$$
第一式正是把 $r$ 次单项式分为上述带幂项及平方自由项。为证第二式，$A_{\mathrm{sf}}$ 的平方自由 $r$ 次生成元都在 $B$，故包含于交集。反过来，若单项式 $u\in A\cap B$，其中的平方自由因子可从两方面读出：由 $u\in A$ 知其支撑含某个 $I$ 的平方自由生成元的支撑 $C$，且 $|C|\le r-1$；由 $u\in B$ 知其支撑至少有 $r$ 个标签。在 $u$ 的支撑内扩充 $C$ 到一个 $r$ 元集合 $D$。从 $D\setminus C$ 去掉一个点，仍有一个 $I$ 的 $(r-1)$ 次单项式，故 $x_D\in A$，且平方自由。它整除 $u$，所以 $u\in A_{\mathrm{sf}}$。这证明了理想相等。

记 $L=A_{\mathrm{sf}}$。三个模 $A,B,L$ 都是 $r$-线性的：$A$ 用引理 25.2，$B$ 用假设，$L$ 用引理 25.1。对
$$
0\longrightarrow L\longrightarrow A\oplus B
   \longrightarrow I_{\langle r\rangle}\longrightarrow0
$$
取长正合列，左箭头由两份包含加异号得到。它在 $\operatorname{Tor}$ 上第一分量 $L\to A$ 已单射，故对任意 $i$，$I_{\langle r\rangle}$ 的 $\operatorname{Tor}_i$ 只是 $A\oplus B$ 的 $\operatorname{Tor}_i$ 的商。于是它也只在 $r+i$ 次，归纳完成；当 $r>n$ 时 $B=0$，同一论证依然适用。$\square$

这一步也给出一个实用检查：对一般带幂生成的 $I$，“删一个重复变量而保持支撑”未必保持成员关系，所以不能去掉平方自由生成的假设。例如 $(x^2,y^2)$ 的所有平方自由部分皆为零，但其二次部分的第一条关系在四次，便不是逐次线性。

## 25.3　只由固定维数的面生成骨架

设 $\Delta$ 含空面但非全单纯形。定义**纯 $q$ 骨架** $\Delta^{[q]}$ 为所有 $q$ 维面生成的子复形：它可包含这些面的子面，但不包含那些虽维数较低、却不能嵌进任何 $q$ 维面的孤立部分。这不同于把所有维数至多 $q$ 的面一概保留的普通骨架。令 $J=I_{\Delta^\vee}$。对 $1\le r\le n$，置 $q=n-r-1$，若 $\Delta$ 存在 $q$ 维面，则
$$
J_{[r]}=I_{(\Delta^{[q]})^\vee}.
\tag{25.2}
$$
因为平方自由 $x_W$ 属 $J$ 当且仅当 $V\setminus W\in\Delta$，而 $|W|=r$ 恰对应右边的 $q$ 维面。纯骨架的极大面正是这些面，所以生成元逐一吻合。若该维数完全没有面，则 $J_{[r]}=0$，无须检查；$q=-1$ 时只取空面，对应全变量之积这个主理想。

由 (25.2)、[上一章 Eagon–Reiner 判据](24_eagon_reiner_linearity_and_depth_duality.md)和定理 25.3，$J$ 逐次线性恰当且仅当每个非空的纯骨架都是 Cohen–Macaulay。这里证明到纯骨架的判定为止。用维数逐步上升的 Cohen–Macaulay 过滤描述同一条件，要再用 Duval 的定理；与逐次线性的联系可参看 [Herzog 与 Hibi 的原论文](https://www.cambridge.org/core/journals/nagoya-mathematical-journal/article/componentwise-linear-ideals/8B338BC71501422B31ED0A44DCD4D713)。

**例 25.4。** 取极大面 $123$ 和 $34$。纯二维骨架是一张三角面，纯一维骨架是三角形的三条边再接一条边 $34$，因连通而是 Cohen–Macaulay；纯零维骨架是一组点，并满足第十章的链接条件。故 $J=(x_4,x_1x_2)$ 逐次线性，虽然最小生成元有两种次数，整个理想没有单一的线性分解。若将那条边挪到另一对与三角形完全不交的点，最高的纯二维骨架保持一张三角面，纯一维骨架却变成两个连通分量，逐次线性便失效。

## 习题

[查看本章题解](SOLUTIONS.md#第二十五章)

<div data-mb-exercise="ch25-ex01">

**练习 25.1。** 对例 25.4 写出所有非零的平方自由次数部分 $J_{[r]}$ 的极小生成元。列出 $J_{\langle2\rangle}$ 中不出现在 $J_{[2]}$ 的二次生成元，分别判断各部分与整个理想的线性性质。

</div>

<div data-mb-exercise="ch25-ex02">

**练习 25.2。** 在 $[6]$ 上取 $\Delta$ 的极大面 $1234,56$。证明最高的纯骨架满足 Cohen–Macaulay，而某一较低骨架不满足。找出相应平方自由部分的一项落在线性带外的 Betti 数。

</div>

<div data-mb-exercise="ch25-ex03">

**练习 25.3。** 添一个幽灵标签 $z$，不向 $\Delta$ 添加任何新面。证明对偶理想变为 $zJ$（在添加变量后的多项式环中），并证明逐次线性不会因此改变。要求用纯骨架判据，并说明多添的标签怎样改变平方自由次数。

</div>

<div data-mb-exercise="ch25-ex04">

**练习 25.4。** 令 $A=(x^2,xy,y^2)\subseteq\mathbb k[x,y]$。用 Koszul 多次数切片比较 $A_{\mathrm{sf}}\to A$ 在多次数 $(1,1)$ 的 $\operatorname{Tor}_0$ 和 $(2,1)$ 的 $\operatorname{Tor}_1$，说明引理 25.1 的单射为何不能在所有多次数上改成满射。

</div>

<div data-mb-exercise="ch25-ex05">

**练习 25.5。** 取 $I=(xy,z)\subseteq\mathbb k[x,y,z]$，在 $r=2$ 时列出式 (25.1) 的 $A,B,L$ 与 $I_{\langle2\rangle}$。验证 $B$ 是二次线性的，再用该短正合列和引理确认 $I_{\langle2\rangle}$ 的线性。

</div>
