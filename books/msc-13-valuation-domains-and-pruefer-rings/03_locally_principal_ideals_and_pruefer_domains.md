# 第三章　局部主理想怎样在全局变得可逆

一个有理数若在每个素数处的约分分母都与该素数互素，它就是整数。同样可以在每个极大理想处局部检查一个元素是否属于给定理想。这个事实让赋值环的局部整除性质产生全局结果。若某个非零有限生成理想在各处都由一个元素生成，各处的生成元可以不同，但它的逆仍可在共同的分式域里构造。

## 3.1 让理想相乘回到单位理想

设 $R$ 是整环，$K=\operatorname{Frac}(R)$。一个**非零分式理想**是非零的 $R$-子模 $I\subseteq K$，并且存在 $0\ne d\in R$ 使 $dI\subseteq R$。例如非零的整理想自身就是分式理想，$xR$ 对每个 $x\in K^\times$ 也是分式理想。两个分式理想的积 $IJ$ 由所有有限和 $\sum_i a_i b_i$ 构成，其中 $a_i\in I,b_i\in J$。乘积仍是分式理想，因为可用两边给定分母的乘积清分母，非零性由整环性质保证。

**定义 3.1（逆分式理想）。** 对非零分式理想 $I$，置
$$
I^{-1}=\{x\in K:xI\subseteq R\}.
$$
若存在分式理想 $J$ 使 $IJ=R$，称 $I$ 可逆。

**命题 3.2（逆的判据）。** $I^{-1}$ 是非零分式理想，且 $I$ 可逆当且仅当 $II^{-1}=R$。这时逆分式理想唯一，且 $I$ 有限生成。

**证明。** 给 $I$ 清分母的非零元 $d$ 属于 $I^{-1}$。任取非零 $a=b/c\in I$，其中 $b,c\in R$ 且均非零。对每个 $x\in I^{-1}$，$xa\in R$，故 $bx=c(xa)\in R$，这给出 $I^{-1}$ 的公共分母。它对 $R$-线性运算封闭，所以是分式理想。

若 $IJ=R$，则 $J\subseteq I^{-1}$，而按定义 $II^{-1}\subseteq R$，因而 $II^{-1}=R$。写 $1=\sum_{i=1}^n a_i b_i$，其中 $a_i\in I,b_i\in J$。对 $x\in I^{-1}$，式子 $x=\sum_i (xa_i)b_i$ 表明 $x\in J$，故 $J=I^{-1}$。同样，对任意 $a\in I$，有 $a=\sum_i(ab_i)a_i$，其中各 $ab_i\in R$，故这些 $a_i$ 生成 $I$。反向若 $II^{-1}=R$，则 $I^{-1}$ 本身就是逆。

例如在 $\mathbb Z$ 中，$I=6\mathbb Z$ 有逆 $\tfrac16\mathbb Z$。在一般整环中，可逆性允许没有全局统一的主生成元。下一节说明如何用各处的局部生成元来证明可逆。

## 3.2 在极大理想处检查分母

对极大理想 $\mathfrak m$，用 $R_{\mathfrak m}=(R\setminus\mathfrak m)^{-1}R\subseteq K$，并把
$$
I_{\mathfrak m}
=\{a/s:a\in I,\ s\in R\setminus\mathfrak m\}
$$
视为 $K$ 中的分式理想。$\mathfrak mR_{\mathfrak m}$ 是这个局部环唯一的极大理想，因为若 $a/s$ 的分子不在 $\mathfrak m$，其逆 $s/a$ 已在环里；分子在 $\mathfrak m$ 的元素组成真理想。

**引理 3.3（逐处成员与逆的局部化）。** 对任意分式理想 $I$，有
$$
I=\bigcap_{\mathfrak m\text{ 极大}}I_{\mathfrak m}
\qquad\text{在 }K\text{ 中}.
\tag{3.1}
$$
若 $I$ 有限生成，则对每个 $\mathfrak m$，
$$
(I^{-1})_{\mathfrak m}=(I_{\mathfrak m})^{-1},
\tag{3.2}
$$
右边相对于环 $R_{\mathfrak m}$ 取逆。

**证明。** 显然 $I$ 包含于 (3.1) 右边。若 $x\notin I$，则
$$
(I:x)=\{r\in R:rx\in I\}
$$
是一个真理想，故包含于某个极大理想 $\mathfrak m$。若 $x\in I_{\mathfrak m}$，则存在 $s\notin\mathfrak m$ 使 $sx\in I$，与 $(I:x)\subseteq\mathfrak m$ 矛盾。

在 (3.2) 中，左边的元素乘 $I_{\mathfrak m}$ 落在 $R_{\mathfrak m}$，给出一个包含。反过来，设 $I=(a_1,\ldots,a_r)$ 且 $xI_{\mathfrak m}\subseteq R_{\mathfrak m}$。对每个 $i$ 取 $s_i\notin\mathfrak m$ 使 $s_i xa_i\in R$。令 $s=\prod_i s_i$。则每个 $sxa_i$ 都在 $R$，所以 $sx\in I^{-1}$，而 $s\notin\mathfrak m$，故 $x\in(I^{-1})_{\mathfrak m}$。

理想积也可逐处计算。因为 $(a/s)(b/t)=(ab)/(st)$，并且有限和可以清同一个分母，$(IJ)_{\mathfrak m}=I_{\mathfrak m}J_{\mathfrak m}$。于是要验证 $II^{-1}=R$，可以先在每一处验证相应的积包含 $1$，再用 (3.1) 把 $1$ 放回全局。

## 3.3 用所有局部环刻画 Prüfer 性

**定义 3.4（Prüfer 整环）。** 若整环 $R$ 的每个非零有限生成理想都可逆，称 $R$ 为 Prüfer 整环。

**定理 3.5（Prüfer 整环的局部判据）。** 整环 $R$ 是 Prüfer 整环，当且仅当对每个极大理想 $\mathfrak m$，$R_{\mathfrak m}$ 是分式域 $K$ 的赋值环。

**证明。** 先假定每个 $R_{\mathfrak m}$ 是赋值环。给定非零有限生成理想 $I$，其 $I_{\mathfrak m}$ 仍非零并有限生成，故由推论 1.3 为 $a_{\mathfrak m}R_{\mathfrak m}$，其中 $a_{\mathfrak m}\ne0$。此主理想在局部环中的逆为 $a_{\mathfrak m}^{-1}R_{\mathfrak m}$。由引理 3.3 与积的局部计算，
$$
(II^{-1})_{\mathfrak m}
=I_{\mathfrak m}(I_{\mathfrak m})^{-1}=R_{\mathfrak m}.
$$
因此 $1$ 出现在每个局部的 $(II^{-1})_{\mathfrak m}$，由 (3.1) 得 $1\in II^{-1}$，故 $I$ 可逆。

反过来，先在任一局部整环 $A$ 中验证可逆分式理想 $J$ 必为主。写 $1=\sum_{i=1}^r a_i b_i$，其中 $a_i\in J,b_i\in J^{-1}$。各项 $a_i b_i$ 都在 $A$，至少一项为单位，否则它们的和会落入极大理想。对该项的 $i$，任何 $x\in J$ 除以 $a_i$ 得
$$
x/a_i=(x b_i)(a_i b_i)^{-1}\in A.
$$
所以 $J=a_i A$。

若 $R$ 是 Prüfer 整环，固定 $\mathfrak m$ 并取 $A=R_{\mathfrak m}$。给任意两个不全为零的 $x,y\in A$，可同乘某个 $s\in R\setminus\mathfrak m$ 使 $sx,sy\in R$。理想 $(sx,sy)$ 在 $R$ 可逆，二者及其逆理想的积局部化后仍为 $A$，故 $(sx,sy)A=(x,y)A$ 可逆。它在 $A$ 中由一个非零元 $z$ 生成。写 $x=zu,y=zv$ 以及 $z=a x+b y$，约去 $z$ 得 $1=au+bv$。因此 $u,v$ 至少一个是单位，$(x,y)A$ 由原来两个元素中的一个生成。于是任意两个主理想可比较，零理想也可比较，由定理 1.2 知 $A$ 是赋值环。

**推论 3.6（两个常用后果）。** 任意 Prüfer 整环在分式域中整闭。若它是 Noetherian 且不是域，则每个极大理想处的局部环都是离散赋值环。

**证明。** 一个在 $R$ 上整的 $x\in K$ 满足同一首一方程，系数在每个 $R_{\mathfrak m}$ 里。由定理 3.5 和推论 1.7，它属于每个 $R_{\mathfrak m}$，故 (3.1) 取 $I=R$ 给出 $x\in R$。若 $R$ 又是 Noetherian，则 $R_{\mathfrak m}$ 的任意理想 $J$ 等于其与 $R$ 之交的扩张，因为任何 $a/s\in J$ 都有 $a\in J\cap R$，反过来分母可逆。$J\cap R$ 有限生成，所以 $J$ 也有限生成，从而局部环 Noetherian。当 $R$ 非域，极大理想 $\mathfrak m$ 非零，其中任意非零元素在局部环仍非零且为非单位。由定理 2.2，该局部环是离散赋值环。

## 3.4 看一个正例和一个局部失败

**例题 3.7（同一个分式域中的两种现象）。** 主理想整环是 Prüfer 整环，因为非零主理想 $aR$ 的逆为 $a^{-1}R$。在 $\mathbb Z$ 的每个极大理想 $(p)$ 处，定理 3.5 对应第一章算过的 $\mathbb Z_{(p)}$。取 $R=\mathbb Z[t]$ 则可看到局部判据失败。极大理想 $\mathfrak m=(2,t)$ 的局部环包含 $2,t$。如果 $t/2=f/g$ 且 $g\notin(2,t)$，则 $tg=2f$；模 $2$ 后，$g$ 的常数项非零，故在 $\mathbb F_2[t]$ 中 $\bar t\bar g$ 不可能为零。如果 $2/t=f/g$，则 $2g=tf$；令 $t=0$ 得 $g(0)=0$，也矛盾。因而在这个局部环中两个主理想都不能包含对方，$R$ 非 Prüfer。

有限生成在这里有具体作用。引理 3.3 只需为有限个生成元找公共分母。若一个理想没有这样的有限名单，逆分式理想与局部化可能不再交换，练习 3.3 给出一个完全可算的例子。

## 习题

[本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1。** 在 $\mathbb Z$ 中计算 $I=(6,10)$、$I^{-1}$ 及 $I_{(2)},I_{(3)}$。指出用 (3.1) 排除 $3\in I$ 时，哪个局部环提供证人。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2。** 令 $A=k[x,y]_{(x,y)}$，$I=(x,y)A$。通过在 $k[x,y]$ 中比较 $rx$ 与 $ry$ 的分式写法，证明 $I^{-1}=A$。说明 $I$ 不可逆。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3。** 对例题 2.4 的 $V$ 和命题 2.5 的 $P$，求 $P^{-1}$、$V_P$ 与 $(P_P)^{-1}$。据此证明 $(P^{-1})_P\subsetneq(P_P)^{-1}$。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4。** 令 $A$ 为练习 2.5 的环。证明它在 $k(t)$ 中的整闭包是 $k[t]_{(t)}$。可先考虑满足 $g(0)\ne0$ 的多项式 $g(t)$，计算 $g(t)g(-t)$ 并说明这在特征二也成立。由此判断 $A$ 是否 Prüfer。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5。** 证明例题 2.4 的 $V$ 是 Prüfer 整环，但命题 2.5 的 $P$ 不可逆。指出这和定义 3.4 相容的原因。

</div>
