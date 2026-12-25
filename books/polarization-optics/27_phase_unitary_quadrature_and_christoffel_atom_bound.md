# 第二十七章　同一批偏振相位矩可以用最少几个离散相位精确实现

前面几章从有限的偏振相位矩恢复正定 Toeplitz 型，并描述下一阶矩的可行圆盘。圆盘边界对应恰好 $n+1$ 个相位原子的概率分布。现在换一种有限维线性代数的视角：把乘以单位圆坐标理解为一个局部等距算子，将它补成酉算子，其谱便给出最少原子的精确求积公式。还可以在不解下一阶矩的情况下，用一个二次型得到指定相位上可能放置的最大概率。

## 27.1　已知矩只定义一个有限次数的 Hilbert 空间

沿用第二十五章，给定 $c_0=1,c_{-j}=\bar c_j$，且 $T_n=[c_{j-i}]_{0\le i,j\le n}$ 正定。$n\ge0$。令 $\mathcal H_n$ 是次数至多 $n$ 的复多项式空间，内积约定第一变量共轭线性、第二变量线性：
$$
 \langle f,g\rangle=f^*T_ng .
 \tag{27.1}
$$
式右侧把多项式写成升幂系数列向量。任意相容的单位圆概率测度 $\nu$ 都使该内积等于 $\int\bar f g\,d\nu$，但不必选定某个 $\nu$。

设 $P_n$ 是首一正交多项式，$p_n$ 是常数项为一的反转多项式，$\delta_n=\|P_n\|^2=\|p_n\|^2>0$，沿用 (25.1)–(25.3) 的约定。两子空间
$$
 \mathcal D=\operatorname{span}\{1,z,\dots,z^{n-1}\},\qquad
 \mathcal E=\operatorname{span}\{z,\dots,z^n\}
$$
（$n=0$ 时均为空间 $\{0\}$）都具有余维一。Toeplitz 型的移位不变性说明
$$
 \langle zf,zg\rangle=\langle f,g\rangle \quad (f,g\in\mathcal D).
$$
因此乘以 $z$ 是从 $\mathcal D$ 到 $\mathcal E$ 的满等距映射。然而对 $P_n$ 直接乘 $z$ 会越过已知的次数范围；缺少的一维方向需要额外指定。

**定理 27.1（全部酉补全）。** 对任意 $|\rho|=1$，唯一的线性酉映射 $U_\rho:\mathcal H_n\to\mathcal H_n$ 满足
$$
 U_\rho f=zf\ (f\in\mathcal D),\qquad U_\rho P_n=\rho p_n.
 \tag{27.2}
$$
所有在 $\mathcal D$ 上等于乘以 $z$ 的酉映射都具有这种形式。其特征多项式为
$$
 Q_\rho(z)=zP_n(z)-\rho p_n(z).
 \tag{27.3}
$$
它有 $n+1$ 个互异单位圆根。

**证明。** 由正交关系，$\mathcal H_n=\mathcal D\oplus^\perp \mathbb CP_n=\mathcal E\oplus^\perp\mathbb Cp_n$。这两个补方向具有相同非零范数。指定从一维补空间到一维补空间的酉映射恰等价于给出单位相位 $\rho$，证明存在和全部性。取向量 $1$，由 (27.2) 知 $U_\rho^j1=z^j$ 对 $0\le j\le n$ 成立，因而 $1$ 是循环向量：这些向量已张成整个空间。于是 $Q_\rho(U_\rho)1=0$，因为 $U_\rho P_n(U_\rho)1=\rho p_n(U_\rho)1$；$Q_\rho(U_\rho)$ 与 $U_\rho$ 交换，所以还消去所有 $U_\rho^j1$，即 $Q_\rho(U_\rho)=0$。若某个非零次数至多 $n$ 的多项式消去 $U_\rho$，则它作用于 $1$ 后给出一个非零多项式向量，矛盾。因此首一最小多项式恰为次数 $n+1$ 的 $Q_\rho$，亦是特征多项式。有限维酉算子可正交对角化，本征值在单位圆上，最小多项式无重根。故结论成立。证毕。

这个证明直接解释了为什么边界相位参数只有一个而不是一个任意矩阵：已有矩固定了一个余维一等距映射。第二十五章的边界反射参数与这里的 $\rho$ 一致。

## 27.2　循环向量的谱测度就是精确离散求积

设 $\zeta_j$ 是 $Q_\rho$ 的 $n+1$ 个根，$v_j$ 是 $U_\rho$ 的一组归一化本征向量，令 $w_j=|\langle v_j,1\rangle|^2$。由于 $1$ 的范数平方为 $c_0=1$，所有权重之和为一；循环性保证每个权重严格正。

**定理 27.2（最少原子精确求积）。** 对任意次数在 $[-n,n]$ 的 Laurent 多项式 $g$，其已知矩泛函满足
$$
 \int g(z)d\nu(z)=\sum_{j=1}^{n+1}w_jg(\zeta_j)
 \tag{27.4}
$$
（左端任取相容测度）。每个 $|\rho|=1$ 给一个实现原矩的概率测度，恰有最少的 $n+1$ 个原子；反过来每份恰有 $n+1$ 个原子的相容测度必由某个 $\rho$ 生成。

**证明。** 对 $0\le k\le n$，
$$
 c_k=\langle1,z^k\rangle=\langle1,U_\rho^k1\rangle
        =\sum_jw_j\zeta_j^k .
$$
负阶结果取共轭，线性组合给 (27.4)。任何相容测度若支持于至多 $n$ 个点，取这些点的消去多项式就会给 $\mathcal H_n$ 中的非零零范数向量，矛盾，所以这里的原子数最小。若某份相容测度 $\eta$ 恰有 $n+1$ 个原子，那么 $\mathcal H_n$ 通过在这些点上取值等距同构到 $L^2(\eta)$（Vandermonde 可逆）。单位圆上的乘以 $z$ 在 $L^2(\eta)$ 是酉映射，将它拉回 $\mathcal H_n$，便在 $\mathcal D$ 上等于乘以 $z$，因而是 (27.2) 的某一补全。其谱测度由 $1$ 在每个点的平方分量决定，正是 $\eta$。证毕。

这就从一个不预选连续或离散谱的正定矩阵，直接产生整个最少原子表示族。从求积角度看，它精确到 Laurent 阶数 $n$，而不是说可以同时精确到任意高阶；不同 $\rho$ 一般会给不同的下一阶矩。

## 27.3　取值泛函的范数决定每个权重

对于单位圆点 $\zeta$，取行向量
$$
 V(\zeta)=(1,\zeta,\dots,\zeta^n),
$$
定义
$$
 k_\zeta(z)=V(z)T_n^{-1}V(\zeta)^*,\qquad
 \mathcal K_n(\zeta)=k_\zeta(\zeta)>0 .
 \tag{27.5}
$$
由 (27.1)，计算得 $\langle k_\zeta,f\rangle=f(\zeta)$。因此 $\mathcal K_n(\zeta)=\|k_\zeta\|^2$ 是点取值泛函范数的平方。此处 $V(\zeta)^*$ 是共轭转置，不是简单转置。

**引理 27.3（最小点值能量）。**
$$
 \min_{\substack{f\in\mathcal H_n\\ f(\zeta)=1}}\|f\|^2
       =\frac1{\mathcal K_n(\zeta)},\qquad
 f_{\min}(z)=\frac{k_\zeta(z)}{\mathcal K_n(\zeta)} .
 \tag{27.6}
$$
最小者唯一。

**证明。** Cauchy–Schwarz 给 $1=|\langle k_\zeta,f\rangle|^2\le\mathcal K_n(\zeta)\|f\|^2$。所给归一化核函数在 $\zeta$ 取值一且达到等号；等号条件要求 $f$ 是 $k_\zeta$ 的倍数，并由点值固定倍数。证毕。

若 $\zeta$ 是 $Q_\rho$ 的根，任意 $f\in\mathcal H_n$ 可分解为 $g+\lambda P_n$、$g\in\mathcal D$。由 $\zeta P_n(\zeta)=\rho p_n(\zeta)$，有 $(U_\rho f)(\zeta)=\zeta f(\zeta)$。写成再生核的关系即 $U_\rho^*k_\zeta=\bar\zeta k_\zeta$，所以 $k_\zeta/\sqrt{\mathcal K_n(\zeta)}$ 是归一化的本征向量。又 $\langle k_\zeta,1\rangle=1$，于是对应的求积权重为
$$
 w(\zeta)=\frac1{\mathcal K_n(\zeta)} .
 \tag{27.7}
$$
因此不必先求 Vandermonde 方程的逆来确定权重。

## 27.4　在一个指定相位上最多能放多少概率

**定理 27.4（指定原子的尖锐质量界）。** 对任意固定单位圆点 $\zeta$，所有实现给定前 $n$ 阶矩的概率测度 $\nu$ 满足
$$
 \nu(\{\zeta\})\le\mathcal K_n(\zeta)^{-1}.
 \tag{27.8}
$$
存在唯一达到该界的相容测度：它就是参数
$$
 \rho=\frac{\zeta P_n(\zeta)}{p_n(\zeta)}
 \tag{27.9}
$$
的最少原子求积测度。

**证明。** 对任何 $f$ 满足 $f(\zeta)=1$，$\nu(\{\zeta\})\le\int|f|^2d\nu=\|f\|^2$，取最小值得 (27.8)。由第二十三章，$p_n$ 在单位圆上不为零，且 $|\zeta P_n(\zeta)|=|p_n(\zeta)|$，故 (27.9) 模为一；其 $Q_\rho$ 的根确实包含 $\zeta$，(27.7) 给界的可达性。

若任一相容测度达到界，则取 (27.6) 的唯一极小者，有 $\int_{\mathbb T\setminus\{\zeta\}}|f_{\min}|^2d\nu=0$。由于 $f_{\min}$ 在 $\zeta$ 非零，其他质量只能落在它的零点上；而它是次数至多 $n$ 的非零多项式，故总体支持至多 $n+1$ 点。由正定性至少 $n+1$ 点，于是由定理 27.2 必是某个最少原子求积测度，而包含 $\zeta$ 的参数只能为 (27.9)。证毕。

也可以从矩阵约束理解这个上界：从相容测度去掉在 $\zeta$ 上质量 $u$ 的原子，剩下的 Gram 矩阵为 $T_n-uV(\zeta)^*V(\zeta)$，它半正定的精确条件就是 $u\le\mathcal K_n(\zeta)^{-1}$。但若要断言剩余测度确实存在，仍须使用有限圆周矩的表示定理或上面构造的极值测度。矩阵秩一条件本身不等于对任意矩问题的完整解法。

## 习题

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 对 $c_1=\cdots=c_n=0$，求 $U_\rho$ 在单项式基中的作用、全部节点及权重。

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 取 $n=1,c_1=r$，$0<r<1$。求指定 $\zeta=1$ 的最大原子质量，并写出达到最大值的完整测度。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 在 (27.2) 的酉补全中，直接计算下一阶矩 $\langle1,U_\rho^{n+1}1\rangle$，核对它处于第二十五章可行圆盘的哪一点。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 对同一补全的两个不同节点 $\zeta,\eta$，证明 $k_\zeta(\eta)=0$，并构造次数至多 $n$ 的节点插值基函数。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 对 $n=1,c_1=i/2$，指定相位 $\zeta=i$，求 Christoffel 质量界、达到界所对应的 $\rho$ 及其两个节点、权重。

</div>
