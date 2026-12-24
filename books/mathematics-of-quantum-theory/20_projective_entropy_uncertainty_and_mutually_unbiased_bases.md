# 第二十章　两组测量基相差很大时，读数的熵至少有多大

同一个纯态沿某组正交基测量时，可能只产生一个确定读数；换一组基，读数就可能分散到整个结果集合。传统的不确定性关系通常比较两个算子的方差，但如果测量结果只有有限个离散值，方差还依赖于人为赋予结果的数值标签。这里改用 Shannon 熵刻画结果分布的不确定性。第19章的相对熵数据处理为这个问题提供了一条直接路线：先去掉某组基中的非对角相干，再比较在另一组基下测量真实态和去相干态所得到的两个分布。

## 20.1 两组正交投影测量

设有限维 Hilbert 空间 $\mathcal H$ 维数为 $d\ge2$，$\rho$ 是密度算子。两组标准正交基记为 $\{|x_i\rangle\}_{i=1}^d$ 与 $\{|z_j\rangle\}_{j=1}^d$，相应投影为 $X_i=|x_i\rangle\langle x_i|$、$Z_j=|z_j\rangle\langle z_j|$。它们各自在单独准备的一份 $\rho$ 上进行测量（不是在同一份态上依次测量），得到概率
$$
 p_i=\operatorname{tr}(X_i\rho),\qquad r_j=\operatorname{tr}(Z_j\rho).
$$
定义 Shannon 熵
$$
 H(X)=-\sum_i p_i\log p_i,\qquad H(Z)=-\sum_j r_j\log r_j .
$$
使用自然对数，约定 $0\log0=0$；若用二进制对数，所有熵与后续对数界统一除以 $\log2$。记状态的混合程度为 von Neumann 熵 $S(\rho)=-\operatorname{tr}(\rho\log\rho)$，并按第18章的支撑约定使用量子相对熵 $D(\rho\Vert\sigma)$。

X 基测量后若丢掉测量结果，会得到去相干通道
$$
 \mathcal X(\rho)=\sum_i X_i\rho X_i=\sum_i p_i X_i.
$$
类似定义 $\mathcal Z$。它们均为完全正且保迹的映射，因为投影自身可作为 Kraus 算子且各组投影之和为恒等。如在 $\mathcal X(\rho)$ 上再作 Z 基测量，其概率为
$$
 q_j=\sum_i t_{ji}p_i,\qquad t_{ji}=|\langle z_j|x_i\rangle|^2.
 \tag{20.1}
$$
矩阵 $T=(t_{ji})$ 的各行及各列和均为一。定义两组基的最大重叠
$$
 c=\max_{i,j}t_{ji}\in[1/d,1].
$$
若两基相同（相差相位或排列亦可），则 $c=1$；若每个重叠平方恰为 $1/d$，则称两组基相互无偏。

## 20.2 用数据处理得到熵界

**引理 20.1（去相干的相对熵代价）。** 对上述投影通道有
$$
 D(\rho\Vert\mathcal X(\rho))=H(X)-S(\rho).
 \tag{20.2}
$$

**证明。** 先令 $\rho$ 正定，此时 $p_i>0$，$\log\mathcal X(\rho)=\sum_i(\log p_i)X_i$，因此
$$
 \operatorname{tr}(\rho\log\mathcal X(\rho))
 =\sum_i p_i\log p_i=-H(X).
$$
代入相对熵定义即得 (20.2)。对于半正定奇异态，若某 $p_i=0$，则 $p_i=\|\rho^{1/2}|x_i\rangle\|^2=0$ 迫使 $|x_i\rangle$ 属于 $\rho$ 的核。故 $\rho$ 的支撑包含在 $\mathcal X(\rho)$ 的支撑之内，且核方向没有任何正权乘负无穷对数的问题；在其他方向按相同谱计算即可得到 (20.2)。

**定理 20.2（两基测量的熵不确定性）。** 对任意有限维态及两组正交基，成立
$$
 H(X)+H(Z)\ge S(\rho)-\sum_j r_j\log q_j
 \ge S(\rho)-\log c.
 \tag{20.3}
$$
第一项中若 $r_j=q_j=0$，规定相应项为零。

**证明。** 对两个态 $\rho,\mathcal X(\rho)$ 同时施行 $\mathcal Z$，使用第19章定理19.3 的相对熵数据处理，
$$
 H(X)-S(\rho)
 =D(\rho\Vert\mathcal X(\rho))
 \ge D(\mathcal Z(\rho)\Vert\mathcal Z\mathcal X(\rho)).
$$
右侧两个矩阵在 Z 基中同时对角，分别有概率 $r_j,q_j$，相对熵为 $\sum_j r_j\log(r_j/q_j)$。该量有限，因为左端有限；因此 $q_j=0$ 必推出 $r_j=0$。整理得 (20.3) 中第一个不等式。由 (20.1) 及 $t_{ji}\le c$，每个 $q_j\le c\sum_i p_i=c$，所以在 $r_j>0$ 的项上 $-\log q_j\ge-\log c$。按 $r_j$ 加权求和，使用 $\sum_jr_j=1$，得到第二个不等式。

对于纯态，$S(\rho)=0$，故不确定性下界只由两基最大重叠决定；混态多出 $S(\rho)$，更强调状态自身的混合程度。公式没有假定两个测量算子可交换，也没有比较人为指派的读数数值，因而只依赖各基的方向关系。

## 20.3 相互无偏基和可取等号的情形

若 $t_{ji}=1/d$ 对所有 $i,j$ 成立，则 $q_j=1/d$，定理20.2 成为
$$
 H(X)+H(Z)\ge \log d+S(\rho).
 \tag{20.4}
$$
这个下界确实可以达到。例如 $\rho=\sum_i p_iX_i$ 是 X 基中对角的任一态，则 $H(X)=S(\rho)$，且 Z 基测得 $r_j=\sum_i p_i/d=1/d$，因此 $H(Z)=\log d$，正好等号成立。将两基对换，Z 基对角态也成立。这里给出的是充分取等情形，而不是所有取等态的完整分类。

**例 20.3（离散 Fourier 基）。** 取标准基 $|x_i\rangle$，编号 $i=0,\ldots,d-1$，令
$$
 |z_j\rangle=\frac1{\sqrt d}\sum_{i=0}^{d-1}e^{2\pi\mathrm i ij/d}|x_i\rangle .
$$
令 $\omega=e^{2\pi\mathrm i/d}$。两个向量的内积为 $d^{-1}\sum_{i=0}^{d-1}\omega^{i(j-k)}$，若 $j=k$ 为一；若不等，由有限几何级数为零。故 Z 基确实正交归一，且每个重叠平方为 $1/d$，所以 (20.4) 适用。例如输入确定的 X 基态时，X 读数完全确定，Z 读数在所有 $d$ 个结果上均匀，熵和恰为 $\log d$。

**例 20.4（二维旋转基）。** 在二维空间中取 $x_1,x_2$ 为标准基，令
$$
 z_1=\cos\theta\,x_1+\sin\theta\,x_2,\qquad
 z_2=-\sin\theta\,x_1+\cos\theta\,x_2 .
$$
最大重叠为 $c=\max(\cos^2\theta,\sin^2\theta)$。当 $\theta=\pi/4$，两基相互无偏，(20.4) 给熵和至少 $\log2+S(\rho)$。若 $\rho=|x_1\rangle\langle x_1|$，则 $H(X)=0$，而
$$
 H(Z)=-\cos^2\theta\log(\cos^2\theta)
       -\sin^2\theta\log(\sin^2\theta).
$$
它始终不小于 $-\log c$，在非零重叠概率都相等时可取等号。该例也说明一般最大重叠界未必是给定两基所允许的最小熵和的精确值。

本章在给定单系统密度算子的情况下讨论独立准备后的两组测量。若还有另一个量子系统保存与测量系统的关联，那么条件读数熵将不同于单独测量系统的边缘熵。下一章给出含量子旁信息的条件熵版本，并用相关纯态说明为何必须区分边缘态与联合态。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 取二维标准基和 Hadamard 基 $(x_1+x_2)/\sqrt2,(x_1-x_2)/\sqrt2$。对标准基中对角的态 $\rho=\operatorname{diag}(u,1-u)$，$0\le u\le1$，求 $c,H(X),H(Z),S(\rho)$，检查 (20.3) 是否取等号。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 例20.4 取 $\theta=\pi/6$ 与输入标准基纯态 $x_1$。求 $c$、熵下界和实际熵和，并判断不等式是否严格。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 在 $d=3$ 中取标准基与离散 Fourier 基，输入态在标准基中对角，谱为 $(1/2,1/3,1/6)$。给出两测量熵和及其与 (20.4) 的关系。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 在标准基与 Hadamard 基中测量 $\rho=\begin{pmatrix}1/2&3/10\\3/10&1/2\end{pmatrix}$，算出两个概率分布和 $S(\rho)$，核对熵界。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 对任意 $d\ge2$ 的两组标准正交基，证明最大重叠 $c\ge1/d$，且 $c=1/d$ 当且仅当二者相互无偏。

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
