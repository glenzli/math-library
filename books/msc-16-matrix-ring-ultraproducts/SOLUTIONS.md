# 习题解答

## 第一章

<div data-mb-solution="ch01-sol01" data-mb-for="ch01-ex01">

**1.1.** 偶数与奇数指标集合互为补集，恰有一个在 $\mathcal U$ 中。若选中偶数，则阶数二在大集合上恒定；若选中奇数，则阶数三在大集合上恒定。分别应用命题 1.1，得到所述 $K$-代数同构。在这个例子里不需要使用非主性，只用超滤子对补集的二择一性质。

</div>

<div data-mb-solution="ch01-sol02" data-mb-for="ch01-ex02">

**1.2.** 令 $u_j,v_j$ 的坐标在 $i\ge j$ 时分别是 $E_{j1},E_{1j}$，在 $i<j$ 时分别为零，则 $u_j e v_j$ 在 $i\ge j$ 处是 $E_{jj}$，其余处为零。求和 $j=1,\ldots,r$ 正好给 $p_r$。若能用 $m<r$ 项表达，则在满足等式且 $i\ge r$ 的大集合上，右侧秩至多 $m$，左侧秩是 $r$，矛盾。这里 $i\ge r$ 为余有限集合，故为大集合。

</div>

<div data-mb-solution="ch01-sol03" data-mb-for="ch01-ex03">

**1.3.** 任意非零双边理想 $I$ 中取 $a\ne0$，由 $\varphi_m$ 得 $1=\sum_{j=1}^m u_j a v_j\in I$，所以 $I=R$。但对给定 $m$ 取 $M_{m+1}(k)$，它是单环，秩一矩阵却在 $m$ 项内生成不了单位。逐个排除这些特定句子 $\varphi_m$，不能排除其他可能的句子或句子集；推论 1.3 还用了超积对一阶理论的保持性。

</div>

<div data-mb-solution="ch01-sol04" data-mb-for="ch01-ex04">

**1.4.** 取可逆矩阵 $P,Q$ 使 $PAQ=D_r=\operatorname{diag}(I_r,0)$，并置 $B=QD_rP$。则
$$
ABA=P^{-1}D_r^3Q^{-1}=P^{-1}D_rQ^{-1}=A .
$$
这个计算也适用于零矩阵。给 $a=[A_i]$ 在每个坐标选一个 $B_i$ 即得 $b=[B_i]$ 满足等式。这次同一个式子 $aba=a$ 在所有坐标使用一份见证，没有项数随阶数增加的问题。

</div>

<div data-mb-solution="ch01-sol05" data-mb-for="ch01-ex05">

**1.5.** 各坐标的矩阵单位或零矩阵表明 $e_j^2=e_j$，且 $e_j e_k=0$ 对 $j\ne k$ 成立。对固定 $j$，$\{i:n_i\ge j\}$ 是大的，所以 $e_j\ne0$。若 $e_{r+1}\in\sum_{j=1}^r e_j R$，左乘 $e_{r+1}$ 后右边为零而左边为 $e_{r+1}$，矛盾。故右理想构成无限严格上升链，$R$ 不满足右理想升链条件，即不是右 Noether 环。

</div>

## 第二章

<div data-mb-solution="ch02-sol01" data-mb-for="ch02-ex01">

**2.1.** 各处都有 $i\le\min(2i,i^3)\le2i$，故定理 2.2 双向应用给出 $\langle p\rangle=\langle q\rangle$。秩 $i\le i^2$ 给 $\langle p\rangle\subseteq\langle s\rangle$。对任何 $m$，在余有限集合 $i>m$ 上均有 $i^2>mi$，于是 $s\notin\langle p\rangle$。最后 $s$ 的相对秩为 $1/i$，故 $s\in J_0$，而 $J_0$ 是双边理想，所以 $\langle s\rangle\subseteq J_0$。

</div>

<div data-mb-solution="ch02-sol02" data-mb-for="ch02-ex02">

**2.2.** 定理 2.2 表明相等当且仅当在两个大集合上，分别有 $r_A\le m_1 r_B$ 与 $r_B\le m_2 r_A$，其中 $r_A,r_B$ 是相应各坐标的秩。取集合的交，再令 $m=\max(m_1,m_2)$，就可用同一个大集合、同一个 $m$。反过来这样的双向界直接给出相同主双边理想。若 $a=0$，则 $\langle a\rangle=0$；由于 $b\in\langle b\rangle$，等式等价于 $b=0$。另一边为零同理。

</div>

<div data-mb-solution="ch02-sol03" data-mb-for="ch02-ex03">

**2.3.** $J_0/J_{\mathrm{bd}}$ 是 $R/J_{\mathrm{bd}}$ 的非零真双边理想：非零来自严格包含，为真来自 $1\notin J_0$。在每个坐标取投影 $P_i$ 为秩 $\lfloor\sqrt{n_i}\rfloor$ 的对角投影，其类模 $J_{\mathrm{bd}}$ 是幂等元，且因这列秩沿 $\mathcal U$ 无界而非零。$I_{n_i}-P_i$ 的秩为 $n_i-\lfloor\sqrt{n_i}\rfloor$，也沿 $\mathcal U$ 无界，所以该幂等元不等于单位。既然幂等元可逆就一定等于单位，它也不是可逆元。

</div>

<div data-mb-solution="ch02-sol04" data-mb-for="ch02-ex04">

**2.4.** 由 $A_i=B_i+(A_i-B_i)$ 及反向分解，得
$$
|\operatorname{rank}A_i-\operatorname{rank}B_i|
\le\operatorname{rank}(A_i-B_i).
$$
因为差的类在 $J_0$，除以 $n_i$ 后得到所需大集合。若相对秩的普通极限相差 $d>0$，则余有限集合上两列至少相差 $d/2$；它不能与相差严格小于 $d/2$ 的大集合相交，违背大集合的有限交性质。因此两普通极限相等。

</div>

<div data-mb-solution="ch02-sol05" data-mb-for="ch02-ex05">

**2.5.** 若 $[A_i]$ 有逆 $[B_i]$，两个逆等式至少在各自大集合的交上成立，那里 $A_i$ 可逆；反之在可逆坐标的大集合上选逆，其余坐标填零即可。$p_i$ 处处少一秩，故 $p$ 不是可逆元且 $p\ne1$。但 $I_i-p_i$ 的秩恒为一，相对秩为 $1/i$，所以 $1-p\in J_0$，在商中 $p$ 的像等于单位。

</div>
