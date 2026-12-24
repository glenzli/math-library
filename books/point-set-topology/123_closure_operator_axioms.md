# 第一百二十三章　由闭包公理重建拓扑

本书开篇通过开集族建立了拓扑空间，并将一个集合的闭包定义为所有包含它的闭集的交。也可以反过来问：如果一张运算表直接告诉我们每个子集的闭包，是否能够唯一恢复它原来的拓扑？哪些子集运算可以成为某种拓扑的闭包，哪些看似类似的运算却不具备这种资格？本章建立 Kuratowski 闭包公理的充要性，给出内部运算的对偶描述，说明连续性与拓扑粗细如何仅由闭包比较决定，并联系前面已经研究过的 Alexandroff 空间。

## 123.1 四条闭包公理

设 $X$ 为集合，$k:\mathcal P(X)\to\mathcal P(X)$ 为一个子集运算。称它满足闭包公理，若对所有 $A,B\subseteq X$ 均有
$$
\begin{aligned}
&k(\varnothing)=\varnothing,\\
&A\subseteq k(A),\\
&k(k(A))=k(A),\\
&k(A\cup B)=k(A)\cup k(B).
\end{aligned}
\tag{123.1}
$$

第四条立即推出保序性。事实上若 $A\subseteq B$，则 $A\cup B=B$，故 $k(B)=k(A)\cup k(B)$，即 $k(A)\subseteq k(B)$。第二条还给 $k(X)=X$。满足这四条的运算称为 Kuratowski 闭包运算。

**定理123.1。** 一个子集运算 $k$ 是某个拓扑的闭包运算，当且仅当它满足 (123.1)，且相应拓扑唯一。

**证明。** 先给定拓扑。空集闭，所以其闭包为空；每个集合包含在其闭包中；闭包本身闭，故再闭包不变。这给前三条。由于两个闭包的并是包含 $A\cup B$ 的闭集，有 $k(A\cup B)\subseteq k(A)\cup k(B)$；另一方面 $A,B$ 都包含于其并，闭包的保序性给反向包含。因此第四条也成立。

反过来假设四条成立，定义闭集候选族
$$
\mathcal F=\{F\subseteq X:k(F)=F\}.
$$
空集和全空间都在其中。对于任意一族成员 $(F_\alpha)$，设 $F=\bigcap_\alpha F_\alpha$。由 $k$ 保序，$k(F)\subseteq k(F_\alpha)=F_\alpha$ 对每个 $\alpha$ 成立，所以 $k(F)\subseteq F$。结合扩张性 $F\subseteq k(F)$ 得相等，因此该族对任意交封闭。对于两个固定成员，$k(F_1\cup F_2)=k(F_1)\cup k(F_2)=F_1\cup F_2$，故对有限并封闭。取 $\mathcal F$ 中元素的补集作为开集，便由 De Morgan 关系得到一个拓扑。

最后对任意 $A$，$k(A)$ 本身为固定点（由幂等性），且包含 $A$，因此是一个含 $A$ 的闭集。若 $F$ 是任意含 $A$ 的闭集，则 $k(A)\subseteq k(F)=F$，所以 $k(A)$ 是所有此类闭集的最小者，正是构造拓扑下的闭包。这也证明了唯一性，因为拓扑的闭集必须正好是闭包运算的固定点。$\square$

只有扩张、保序、幂等性还不够；必须同时有空集保持与有限并保持。例如可取三元素集合，让任一非空集合都被映到全空间，这实际给出平凡拓扑。但若定义一个运算把空集也映到全空间，即使其他三条成立，它仍不是任何拓扑的闭包。

## 123.2 内部公理的对偶形式

令 $c$ 为补集运算 $c(A)=X\setminus A$，定义
$$
i(A)=c(k(c(A))).
\tag{123.2}
$$
若 $k$ 是拓扑闭包，则 $i$ 正是内部运算。这是因为含 $c(A)$ 的最小闭集取补后，给出包含于 $A$ 的最大开集。

**命题123.2。** 运算 $i$ 是某个拓扑的内部运算，当且仅当对所有 $A,B$ 满足
$$
i(X)=X,\quad i(A)\subseteq A,\quad
i(i(A))=i(A),\quad i(A\cap B)=i(A)\cap i(B).
$$

**证明。** 补集运算是反序的自逆映射，且交换并与交。因此若 $k$ 满足 (123.1)，则 $i=ckc$ 的四条性质逐一由其对偶得到：空集保持变为全空间保持，扩张性变为收缩性，两次运算仍为一次，有限并保持变为有限交保持。反过来若 $i$ 满足四条，则 $k=cic$ 满足 (123.1)，由定理123.1 得它是某拓扑的闭包，进而由 (123.2) 知 $i$ 是该拓扑的内部。$\square$

因此拓扑也可从内部运算的所有固定点直接读出，它们恰为开集。

## 123.3 拓扑粗细与连续性

设同一集合 $X$ 上有两个拓扑 $\tau_1,\tau_2$，其闭包运算记为 $k_1,k_2$。

**命题123.3。** $\tau_1$ 比 $\tau_2$ 粗（即 $\tau_1\subseteq\tau_2$），当且仅当 $k_2(A)\subseteq k_1(A)$ 对每个 $A\subseteq X$ 成立。

**证明。** 若 $\tau_1\subseteq\tau_2$，则 $\tau_1$ 中闭集全部在 $\tau_2$ 中闭，因此后者的含 $A$ 闭集族更多，其交包含于前一族之交，得到所需包含。反过来若该包含成立，取任意 $\tau_1$ 闭集 $F$。有 $F\subseteq k_2(F)\subseteq k_1(F)=F$，故 $F$ 也是 $\tau_2$ 闭集。取补后得到 $\tau_1\subseteq\tau_2$。$\square$

对两个不同拓扑空间 $X,Y$，其闭包运算分别为 $k_X,k_Y$。第2章的连续性刻画可以写成
$$
f\text{ 连续}\quad\Longleftrightarrow\quad
f(k_X(A))\subseteq k_Y(f(A))\quad(\forall A\subseteq X).
\tag{123.3}
$$
为再次核对反向，只需对任意 $Y$ 中闭集 $F$ 取 $A=f^{-1}(F)$。若右侧包含成立，则 $f(k_X(A))\subseteq k_Y(f(A))\subseteq F$，从而 $k_X(A)\subseteq f^{-1}(F)=A$，由扩张性知为等号。所以每个闭集原像都闭，得连续性。正向则从连续映射的闭集原像性质、或从开邻域定义立即得到。

## 123.4 任意并保持与 Alexandroff 拓扑

闭包公理只要求有限并保持。若进一步有
$$
k\left(\bigcup_\alpha A_\alpha\right)=\bigcup_\alpha k(A_\alpha)
\tag{123.4}
$$
对任意集合族成立，则可以从单点闭包直接恢复所有集合闭包。

**命题123.4。** 一个拓扑是 Alexandroff 拓扑，当且仅当其闭包保持任意并。在该情形
$$
k(A)=\bigcup_{x\in A}k(\{x\}).
$$

**证明。** 若拓扑 Alexandroff，则任意交开集仍开，取补知任意并闭集仍闭。因此 $\bigcup_\alpha k(A_\alpha)$ 是包含 $\bigcup_\alpha A_\alpha$ 的闭集，故包含其闭包。保序性给对每个 $\alpha$ 的 $k(A_\alpha)\subseteq k(\bigcup_\alpha A_\alpha)$，求并得到反向包含，证明 (123.4)。

反过来若 (123.4) 成立，对任意闭集族 $(F_\alpha)$，有
$$
k\left(\bigcup_\alpha F_\alpha\right)=\bigcup_\alpha F_\alpha,
$$
所以闭集任意并仍闭，取补得开集任意交仍开。最后把 $A$ 写成其单点子集的并并使用 (123.4)，即得所述公式。$\square$

这正好衔接第119章通过特化预序恢复 Alexandroff 拓扑的结论：由关系 $x\preceq y\Leftrightarrow x\in k(\{y\})$ 可取得全部单点闭包，任意并公式又恢复所有集合闭包。一般空间即使所有单点都是闭的，也可能存在非闭集合，例如实数空间的开区间，所以一般拓扑不能由特化预序恢复。

## 习题

<div data-mb-exercise="ch123-ex01">

**123.1** 对任意非空集合 $X$，定义 $k(\varnothing)=\varnothing$，且非空 $A$ 的 $k(A)=X$。验证四条公理，并求相应的拓扑。

</div>

<div data-mb-exercise="ch123-ex02">

**123.2** 在 $X=\{a,b\}$ 中定义 $k(A)$ 在 $A\ne X$ 时等于空集，在 $A=X$ 时等于 $X$。找出它违反的闭包公理，说明为什么不能是拓扑闭包。

</div>

<div data-mb-exercise="ch123-ex03">

**123.3** 给定两元素链 $0<1$ 的上集拓扑，求四个子集的闭包及内部，并核对内部和补集闭包的对偶关系。

</div>

<div data-mb-exercise="ch123-ex04">

**123.4** 在同一非空集合上比较离散拓扑和平凡拓扑的闭包运算，直接按定理123.1的固定点描述及命题123.3核对粗细关系。

</div>

<div data-mb-exercise="ch123-ex05">

**123.5** 在通常实数拓扑中取 $A_n=\{1/n\}$（$n\ge1$），比较 $\bigcup_n k(A_n)$ 与 $k(\bigcup_n A_n)$，指出这与 Alexandroff 性有什么联系。

</div>
