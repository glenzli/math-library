# 第四十一章　哪些外部算子能同时在左右乘回原代数

一个有界算子未必紧，但与任一紧算子相乘，仍然可以得到紧算子。对一般无单位代数，也会遇到这种外部的左、右乘法。怎样知道两边给的是同一个算子，又怎样使判据不依赖于最初选择的忠实表示？本章由逼近单位构造这个共同的乘子，再说明它如何作用于其他表示。

## 41.1　先在一个非退化表示中定义

用[第三十七章](37_abstract_cstar_positivity_and_gelfand_naimark.md)的等距表示和[第三十八章](38_approximate_identities_and_closed_ideals.md)的作用子空间，把 $\mathcal A$ 实现为 $\mathcal B(H)$ 的一个非退化闭星子代数。限制到作用子空间不改变算子范数，因为原表示在正交补为零。若 $\mathcal A=\{0\}$，则取 $H=\{0\}$，以下乘子代数为零。

**定义 41.1（乘子代数）。** 在这个表示中，令
$$
M(\mathcal A)=\{T\in\mathcal B(H): T a\in\mathcal A,\ a T\in\mathcal A\text{ 对每个 }a\in\mathcal A\}.
\tag{41.1}
$$
这里 $T$ 不要求与 $\mathcal A$ 交换，也不要求属原代数。由乘法结合律，这是含 $I_H$ 的代数；取伴随会交换两个条件；范数极限因 $\mathcal A$ 闭而保留条件。因此 $M(\mathcal A)$ 是 $C^*$ 代数，$\mathcal A$ 是其中的闭双侧理想。若 $T\mathcal A=0$，则 $T$ 在稠密的 $\operatorname{span}\mathcal A H$ 上为零，故 $T=0$；若 $\mathcal A T=0$，取伴随即化到前一情形。也就是说，$\mathcal A$ 作为理想是本质的：此处指没有非零乘子能把整个理想左乘成零。

若 $\mathcal A$ 含幺，非退化性使其单位是 $I_H$，故 $T=T I_H\in\mathcal A$，从而 $M(\mathcal A)=\mathcal A$。若 $\mathcal A=\mathcal K(H)$，则 $M(\mathcal A)=\mathcal B(H)$：秩一算子 $\theta_{u,v}\xi=u\langle v,\xi\rangle$ 满足 $T\theta_{u,v}=\theta_{Tu,v}$、$\theta_{u,v}T=\theta_{u,T^*v}$，再由有限秩的范数稠密性得到两侧保持紧算子。即使单位化只允许在紧算子上加一个标量，乘子代数却允许所有有界算子。

## 41.2　只从代数内部的两张乘法表重建乘子

**定理 41.2（双中心化子表述）。** 给定有界复线性映射 $L,R:\mathcal A\to\mathcal A$。存在唯一 $T\in M(\mathcal A)$ 满足 $L(a)=Ta$、$R(a)=aT$，当且仅当对任意 $a,b\in\mathcal A$，
$$
 L(ab)=L(a)b,\qquad R(ab)=aR(b),\qquad aL(b)=R(a)b .
\tag{41.2}
$$
此时 $\|T\|=\|L\|=\|R\|$。这样的对 $(L,R)$ 称为双中心化子。

**证明。** 由一个乘子得到的 $L,R$ 满足 (41.2)，且范数不超过 $\|T\|$，这来自具体代数的次乘性。反过来，取任一正收缩逼近单位 $(e_\alpha)_\alpha$。对 $\xi\in H$ 和 $a\in\mathcal A$，
$$
L(e_\alpha)a\xi=L(e_\alpha a)\xi\longrightarrow L(a)\xi.
$$
这些限值也在有限线性组合上存在，对选取的同一个向量不依赖它被写成哪组和，因为每一项 $L(e_\alpha)$ 已是有界算子。此外 $\|L(e_\alpha)\|\le\|L\|$，故极限给出稠密子空间上有界的线性映射，唯一延拓为 $T\in\mathcal B(H)$，有 $\|T\|\le\|L\|$。由构造 $Ta=L(a)$。对任意 $a,b\in\mathcal A$ 及 $\xi\in H$，
$$
aT b\xi=aL(b)\xi=R(a)b\xi.
$$
稠密性给 $aT=R(a)$，故 $T$ 属于 (41.1)，且 $L,R$ 都由它给出。两个同样实现 $L$ 的算子在 $\mathcal A H$ 上相同，故唯一。

上面已得 $\|T\|=\|L\|$。又 $e_\alpha T=R(e_\alpha)$，而命题 38.4 给 $e_\alpha\to I_H$ 的强收敛，所以对任意向量 $\xi$，
$$
\|T\xi\|=\lim_\alpha\|R(e_\alpha)\xi\|\le\|R\|\|\xi\|.
$$
结合显然的反向界，得到 $\|T\|=\|R\|$。这里仅用强收敛，不声称 $e_\alpha T$ 对一般乘子在范数下趋于 $T$。

两个乘子的和按分量相加；乘积和伴随在相应的对上是
$$
 (L_1,R_1)(L_2,R_2)=(L_1\circ L_2,R_2\circ R_1),\qquad
 (L,R)^*=\bigl(a\mapsto R(a^*)^*,\,a\mapsto L(a^*)^*\bigr).
\tag{41.3}
$$
这些公式由 $T_1T_2a=T_1(T_2a)$、$aT_1T_2=(aT_1)T_2$ 及取伴随得到。由此，(41.2)、(41.3) 和范数公式都只用 $\mathcal A$，改变等距非退化表示也得到同一乘子代数的等距星同构。它在原 $\mathcal A$ 上保留 $a\mapsto(L_a,R_a)$，其中 $L_a(b)=ab$、$R_a(b)=ba$。

## 41.3　把乘子送入另一套表示

**命题 41.3（非退化表示的唯一含幺延拓）。** 对任一非退化星表示 $\rho:\mathcal A\to\mathcal B(K)$，有唯一含幺星同态 $\widetilde\rho:M(\mathcal A)\to\mathcal B(K)$ 延拓 $\rho$。若 $T$ 的双中心化子为 $(L_T,R_T)$，则
$$
\widetilde\rho(T)=\operatorname*{s-lim}_\alpha \rho(L_T(e_\alpha)).
\tag{41.4}
$$
此外 $\widetilde\rho(T)\rho(a)=\rho(L_T(a))$，$\rho(a)\widetilde\rho(T)=\rho(R_T(a))$。

**证明。** $\rho$ 由命题 38.4 证明中的估计可知是收缩。在稠密的 $\operatorname{span}\rho(\mathcal A)K$ 上，(41.2) 给
$$
\rho(L_T(e_\alpha))\rho(a)\xi
=\rho(L_T(e_\alpha a))\xi
\longrightarrow \rho(L_T(a))\xi.
$$
算子范数一致不超过 $\|T\|$，从而极限推广为整个 $K$ 上的强极限，并给出左乘公式。右乘公式在 $\rho(b)\xi$ 上展开并用 $aL_T(b)=R_T(a)b$，再靠稠密性成立。第一条公式和乘子乘积的左侧复合规则给线性与乘法性：两边的算子在稠密生成向量 $\rho(a)\xi$ 上相等。对右乘公式取伴随得到
$$
\widetilde\rho(T)^*\rho(a)=\rho(R_T(a^*)^*)=\rho(L_{T^*}(a)),
$$
同样由稠密性得保持伴随。单位乘子的左作用是恒等，所以延拓含幺；对 $T\in\mathcal A$，第一条公式和稠密性给 $\widetilde\rho(T)=\rho(T)$。任何延拓都满足相同左乘公式，因而唯一。$K=\{0\}$ 时这些公式都在零算子代数中成立，约定其恒等算子为零。

## 习题

[查看本章题解](SOLUTIONS.md#第四十一章)

<div data-mb-exercise="ch41-ex01">

**练习 41.1（趋零序列的所有乘子）。** 将 $c_0(\mathbb N)$ 按坐标乘法表示在 $\ell^2(\mathbb N)$ 上，求 $M(c_0(\mathbb N))$ 的具体形状和范数。它与第三十七章计算的单位化有何不同？给出一个在前者但不在后者的元素。

</div>

<div data-mb-exercise="ch41-ex02">

**练习 41.2（左右作用何时来自同一个矩阵）。** 在 $M_2(\mathbb C)$ 中取 $p=E_{11}$，令 $L(a)=pa$。先取 $R(a)=pa$，找出 (41.2) 失败的一项及相应的矩阵输入；然后确定唯一能和 $L$ 配对的 $R$。说明为何不能规定两个映射在每个输入上都相等。

</div>

<div data-mb-exercise="ch41-ex03">

**练习 41.3（更大的代数怎样映入乘子代数）。** 设 $\mathcal C$ 为含幺 $C^*$ 代数，$\mathcal A$ 是它的非零闭双侧理想。证明 $c\mapsto(a\mapsto ca,\ a\mapsto ac)$ 给出含幺星同态 $\mathcal C\to M(\mathcal A)$，其核是 $\{c:c\mathcal A=0\}$。若 $\mathcal C=M_2(\mathbb C)\oplus\mathbb C$、$\mathcal A=M_2(\mathbb C)\oplus0$，求这张映射和它的核。

</div>

<div data-mb-exercise="ch41-ex04">

**练习 41.4（同一个乘子为什么有不同的左、右缺陷）。** 令 $S$ 是 $H=\ell^2(\mathbb N_0)$ 上的单边右移，$p_n$ 为前 $n$ 个坐标的投影，$n\ge1$。求 $Sp_nS^*$ 和 $S^*p_nS$，证明 $Sp_n\to S$ 强收敛但不在范数下收敛，并用 (41.3) 计算乘子 $S^*S$ 和 $SS^*$ 的双中心化子。

</div>

<div data-mb-exercise="ch41-ex05">

**练习 41.5（删掉非退化假设）。** 在 $H=\ell^2(\mathbb N_0)$ 上定义两个等距算子 $U_0e_n=e_{2n}$、$U_1e_n=e_{2n+1}$。设 $\rho:\mathcal K(H)\to\mathcal B(H\oplus\mathbb C)$ 为 $\rho(k)=k\oplus0$。证明 (41.4) 在这个表示中给出 $T\mapsto T\oplus0$，并证明不存在含幺星同态 $\mathcal B(H)\to\mathcal B(H\oplus\mathbb C)$ 延拓 $\rho$。提示：延拓必须和有限秩投影的强极限 $I_H\oplus0$ 交换吗？先证明两个分量对延拓算子都不变，不要先假设延拓保持强收敛。

</div>
