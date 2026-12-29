# #h-68f2f9e5e4d62204 光滑单射的面积公式

在第一章，$\mathcal H^s$ 以 $\sum_j(\operatorname{diam}U_j)^s$ 计费，没有在前面乘常数。取正整数 $m$，用单位立方体校准这个常数。这里先补上把 Borel 集用于可列可加的依据。设 $\mu=\mathcal H^m$，对距离严格为正的两个集合 $E,F$，当覆盖尺度小于两者距离时，没有任何盖片能同时接触两者。将盖片分开并让尺度趋于零，得到 $\mu(E\cup F)=\mu(E)+\mu(F)$。

定理 #h-4c0262a6cd0fe497（光滑单射的面积公式）：设 $U\subseteq\mathbb R^m$ 是开集，$1\le m\le n$，$F:U\to\mathbb R^n$ 为 $C^1$ 单射，且每个点的 $DF(x)$ 都满列秩。则对每个 Borel 集 $E\subseteq U$，$F(E)$ 是 Borel 集，并且
$$
\mathscr H^m(F(E))=\int_E J_m DF(x)\,d\mathcal L^m(x).
\tag{8.3}
$$
若 $w:F(E)\to[0,\infty]$ 为 Borel 函数，还可以带权积分：
$$
\int_{F(E)} w\,d\mathscr H^m
=\int_E w(F(x))J_m DF(x)\,d\mathcal L^m(x).
\tag{8.4}
$$

**证明。** 先取一个闭立方体 $Q\subset U$，令 $E\subset Q$。$F$ 在 $Q$ 上的限制是紧空间到 Hausdorff 空间的连续单射，故是到其闭像的同胚。因此每个这样的 $F(E)$ 都是 Borel 集。由满秩及紧致性，
$$
s_Q=\min_{\substack{x\in Q\\ |v|=1}}|DF(x)v|>0.
$$
将 $Q$ 划分为直径至多 $\delta$ 的不交 Borel 小块 $Q_j$，每块是小闭立方体去掉某些重复公共面所得，选取小闭立方体内一点 $x_j$，记 $A_j=DF(x_j)$。对同块内 $x,y$，连接它们的线段留在相应的闭立方体。由积分形式的中值公式和 $DF$ 在 $Q$ 上的一致连续性，
$$
|F(x)-F(y)-A_j(x-y)|
\le \omega_Q(\delta)|x-y|
\le \frac{\omega_Q(\delta)}{s_Q}|A_j(x-y)| ,
$$
其中 $\omega_Q(\delta)$ 为 $DF$ 在距离不超过 $\delta$ 的两点上的最大算子范数差，且趋于零。记 $\varepsilon_\delta=\omega_Q(\delta)/s_Q<1$（细网格时可保证）。因此，$A_j(x)$ 到 $F(x)$ 的对应在该块上把距离缩放在 $1-\varepsilon_\delta$ 和 $1+\varepsilon_\delta$ 之间。对这个映射及其逆分别用 Lipschitz 覆盖估计，并用（8.2）计算线性像，得到
$$
(1-\varepsilon_\delta)^m J_m A_j\,\mathcal L^m(E\cap Q_j)
\ \le\ \mathscr H^m(F(E\cap Q_j))
\ \le\ (1+\varepsilon_\delta)^m J_m A_j\,\mathcal L^m(E\cap Q_j).
$$
由于 $F$ 单射，各块的像不交，可以相加。$J_m DF$ 在 $Q$ 上一致连续，故中间使用的标签和 $\sum_j J_m A_j\,\mathcal L^m(E\cap Q_j)$ 收敛到 $\int_E J_m DF$：标签值与原被积函数之差的一致上界趋于零，乘以有限的 $\mathcal L^m(Q)$ 即得。这不要求 $E$ 本身有规则边界。夹逼便得到（8.3）。

一般的 $U$ 可用可数个闭立方体 $Q_j\subset U$ 覆盖。依次去掉已经覆盖过的部分，将 $E$ 分成不交 Borel 集，每一块包含在某个闭立方体中。它们的像为 Borel 且不交；用可列可加性得到全局的（8.3）和 Borel 性。对 $F(E)$ 的 Borel 子集的指示函数，式（8.4）就是（8.3）用于相应的 Borel 原像；推广到非负简单函数并单调取极限，即得带权公式。
