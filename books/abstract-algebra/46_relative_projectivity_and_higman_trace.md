# 第四十六章　相对投射模与 Higman 相对迹判据

当域的特征整除有限群的阶时，通常的群平均投影不再适用。本章引入相对投射模，证明相对投射性等价于诱导–限制余单位的分裂，继而以子群端同态的相对迹给出 Higman 判据及 Sylow 子群检测定理。

全章设 $G$ 为有限群、$k$ 为域、$H\le G$；除非另加说明，模均指有限维左模。对 $kH$ 模 $N$，记 $\operatorname{Ind}_H^G N=kG\otimes_{kH}N$；对 $kG$ 模 $M$，记 $\operatorname{Res}_H^G M$ 为限制到 $H$ 的模。

## 46.1 诱导–限制的截面判据

称 $G$-模 $M$ **相对于 $H$ 投射**，若它是某一 $\operatorname{Ind}_H^G N$ 的直和项。令

$$
 \epsilon_M:kG\otimes_{kH}\operatorname{Res}_H^G M\longrightarrow M,
 \qquad g\otimes m\longmapsto gm.
$$

**命题。** $M$ 相对于 $H$ 投射，当且仅当 $\epsilon_M$ 具有 $G$-线性截面。

**证明。** 若存在截面，则 $M$ 为诱导模的直和项。反之，先考虑诱导模 $B=kG\otimes_{kH} N$ 本身。它具有截面

$$
 s_B:g\otimes n\longmapsto g\otimes(1\otimes n).
$$

对 $h\in H$，由于外层张量的平衡关系及内层张量的平衡关系，$gh\otimes(1\otimes n)=g\otimes(h\otimes n)=g\otimes(1\otimes hn)$；故 $s_B$ 良定义，且左乘公式表明它为 $G$-等变映射。直接计算 $\epsilon_Bs_B(g\otimes n)=g\otimes n$。若 $M$ 为 $B$ 的直和项，取等变映射 $j:M\to B$、$p:B\to M$ 满足 $pj=\operatorname{id}_M$，定义 $s_M=(1\otimes p)s_Bj$，其中 $1\otimes p$ 是限制 $p$ 后再施加诱导函子所得的映射。由 $\epsilon_M(1\otimes p)(g\otimes b)=gp(b)=p(gb)=p\epsilon_B(g\otimes b)$，得 $\epsilon_Ms_M=p\epsilon_Bs_Bj=pj=\operatorname{id}_M$，故所需截面存在。

## 46.2 Higman 相对迹判据

对 $f\in\operatorname{End}_{kH}(M)$ 定义

$$
 \operatorname{Tr}_H^G(f)=\sum_{gH\in G/H}gfg^{-1}
    \in\operatorname{End}_{kG}(M).
$$

这里 $gfg^{-1}$ 指 $m\mapsto gf(g^{-1}m)$。由于 $f$ 与 $H$ 的作用交换，更换左陪集代表元不改变求和项；全群的共轭作用仅置换求和项。

**定理（Higman 相对迹判据）。** $M$ 相对于 $H$ 投射，当且仅当 $\operatorname{id}_M$ 属于 $\operatorname{Tr}_H^G$ 的像。

**证明。** 按 $G/H$ 将目标诱导模表示为各个 $g\otimes M$ 所对应的向量空间的直和。对 $H$-线性 $f$，令

$$
 S_f(m)=\sum_{gH\in G/H}g\otimes f(g^{-1}m).
$$

若将代表元 $g$ 更换为 $gh$（$h\in H$），则由 $H$-线性及平衡关系得 $gh\otimes f(h^{-1}g^{-1}m)=g\otimes f(g^{-1}m)$，故 $S_f$ 与代表元选择无关。对 $a\in G$，在 $aS_f(m)$ 的和式中以 $ag$ 作为 $G/H$ 的代表集，因 $(ag)^{-1}am=g^{-1}m$ 可知 $aS_f(m)=S_f(am)$，故 $S_f$ 等变。反过来，固定含1的左陪集代表集，将任一等变映射 $S:M\to\operatorname{Ind}_H^G\operatorname{Res}_H^G M$ 的单位陪集坐标记为 $f:M\to M$。由于 $H$ 保持单位陪集且将其余陪集置换于其余陪集，该坐标投影与 $H$ 作用交换，故 $f$ 为 $H$-线性映射。由 $S(g^{-1}m)=g^{-1}S(m)$，取等式两边单位陪集坐标，得 $S(m)$ 的 $g\otimes M$ 坐标恰为 $f(g^{-1}m)$，故 $S=S_f$。最后 $\epsilon_MS_f(m)=\sum_{gH}gf(g^{-1}m)=\operatorname{Tr}_H^G(f)(m)$。因此截面存在等价于恒等映射属于相对迹的像。

## 46.3 指数判据及 Sylow 子群检测

若整数 $[G:H]$ 在 $k$ 中可逆，取 $f=[G:H]^{-1}\operatorname{id}_M$，相对迹恰为恒等，故任意 $M$ 都相对于 $H$ 投射。若 $[G:H]=0$ 在 $k$ 中成立，且 $\dim_k M$ 在 $k$ 中不为零，则相对投射性不成立：对假设的等式 $\operatorname{Tr}_H^G(f)=\operatorname{id}_M$ 取普通矩阵迹，左端为 $[G:H]\operatorname{tr}_k(f)=0$（迹在共轭下不变），右端为 $\dim_k M\ne0$，矛盾。这里的整数等式均指整数在域中的像。反之，若指数在域中为零而维数也在域中为零，不能由此推出相对投射性；习题46.2给出反例。

![相对迹为三个共轭坐标投影之和](assets/ch46-higman-relative-trace-coordinate-projections.svg)

图46.1　对 $k=\mathbb F_3$、$G=C_3=\langle s\rangle$ 的左正则模 $kG$，$f$ 为单位元坐标投影。三个共轭坐标投影之和为恒等算子，即相对迹等于恒等；而恒等算子的普通矩阵迹在 $k$ 中为零。这说明相对迹与通常的矩阵迹并非同一类型的映射。

**推论（Sylow 检测）。** 若 $\operatorname{char}k=p>0$ 且 $P$ 为 Sylow $p$ 子群，则一个 $M$ 为投射 $kG$ 模，当且仅当 $\operatorname{Res}_P^G M$ 是投射 $kP$ 模。

**证明。** 取全部右陪集 $Pg$ 的代表元集 $D$，有左 $kP$-模分解 $kG=\bigoplus_{g\in D}kP\,g$，各项同构于自由秩一左 $kP$ 模。所以自由 $kG$ 模限制到 $P$ 仍自由，限制保持直和项，故投射模限制后仍投射。反之，若限制模为投射 $kP$ 模，则为有限秩自由 $kP$ 模的直和项。施加诱导函子保持分裂映射，且 $kG\otimes_{kP}(kP)^r\cong(kG)^r$，故诱导该限制模所得为投射 $kG$ 模。又因 Sylow 子群指数 $[G:P]$ 在 $k$ 中可逆，Higman 判据保证 $M$ 相对于 $P$ 投射。由第一节的截面判据，$M$ 为上述诱导模的直和项，因此是投射 $kG$ 模。

对 $H=\{1\}$，相对投射性恰是通常的投射性，因为从平凡子群诱导得到的恰为自由群代数模。下一章将利用其他 $p$ 子群刻画非投射的不可分解表示。

## 习题

<div data-mb-exercise="ch46-ex01">

若 $K\le H\le G$，用左陪集代表证明 $\operatorname{Tr}_K^G=\operatorname{Tr}_H^G\operatorname{Tr}_K^H$。说明相对于 $K$ 投射蕴含相对于 $H$ 投射。

</div>

<div data-mb-exercise="ch46-ex02">

若 $M\ne0$ 且 $G$ 在 $M$ 上作用平凡，判定它何时相对于 $H$ 投射，并说明在特征 $p$ 时维数是 $p$ 的倍数也未必能保证相对投射性。

</div>

<div data-mb-exercise="ch46-ex03">

取左正则模 $kG$，令 $f$ 为相对于群元素基的单位元坐标投影，即 $f(1)=1$、$f(x)=0$ 对每个 $x\in G\setminus\{1\}$。直接计算 $\operatorname{Tr}_{\{1\}}^G(f)$，不使用群阶的逆元。

</div>

<div data-mb-exercise="ch46-ex04">

证明传递置换模 $k[G/H]$ 相对于 $H$ 投射。若 $[G:H]=0$ 于 $k$，证明其中由所有陪集基向量之和张成的常值子模不是 $G$-模直和项。

</div>

<div data-mb-exercise="ch46-ex05">

设 $G=S_3,k=\mathbb F_2,H=\langle(12)\rangle$。对任意 $M$，构造 $\epsilon_M$ 的一个显式的等变截面。同时说明任一奇数维的 $M$ 都不可能是投射 $kG$ 模。

</div>

[查看本章题解](SOLUTIONS.md#第四十六章)
