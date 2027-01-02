# 第一百四十一章　对称张量、齐次多项式与极化恒等式

普通高阶张量由多个因子指标共同索引其坐标，如果置换张量因子的次序不改变张量，它便具有额外的对称性。对任意张量取所有因子排列的平均，可以提取其完全对称的部分。这个空间与固定次数的齐次多项式之间有自然的线性对应；同时，一个对称多线性形式仅由对角取值就能够唯一确定。本章通过排列作用、组合计数和极化恒等式建立上述线性对应，说明哪些信息会在对称化时被保留，又如何从对角值恢复原来的多线性形式。

## 141.1 排列作用与对称化投影

设 $V$ 为实或复 $n$ 维向量空间，$n\ge1$，考虑 $k$ 次张量积 $V^{\otimes k}$，其中 $k\ge1$。对任意排列 $\pi\in S_k$，定义线性算子
$$
P_\pi(v_1\otimes\cdots\otimes v_k)
=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(k)}.
$$
此定义由纯张量的映射线性延拓到整个张量空间。逆排列的记号保证 $P_\pi P_\eta=P_{\pi\eta}$。称在所有 $P_\pi$ 下不变的张量为完全对称张量，其子空间记为 $\operatorname{Sym}^k V$。

定义平均算子
$$
\mathcal S_k=\frac1{k!}\sum_{\pi\in S_k}P_\pi.
$$

**定理 141.1（对称化投影）。** $\mathcal S_k$ 是到 $\operatorname{Sym}^kV$ 的线性投影。若 $V$ 带内积，张量空间配备标准张量积内积，则 $\mathcal S_k$ 还是正交投影。

**证明。** 对任意固定 $\eta\in S_k$，有
$$
P_\eta\mathcal S_k=\frac1{k!}\sum_{\pi\in S_k} P_{\eta\pi}
=\mathcal S_k,
$$
因为左乘固定排列给出排列群上的双射。因此 $\mathcal S_k$ 的像包含于对称张量空间。反过来若 $w$ 是对称张量，则每项 $P_\pi w=w$，所以 $\mathcal S_kw=w$。因此其像恰为该空间、且 $\mathcal S_k^2=\mathcal S_k$，即投影。

在张量积内积下，排列因子不改变纯张量间的内积，故 $P_\pi$ 为等距可逆映射，伴随为 $P_{\pi^{-1}}$。对排列算子取平均得到
$$
\mathcal S_k^*=\frac1{k!}\sum_\pi P_{\pi^{-1}}=\mathcal S_k.
$$
自伴且幂等，所以是正交投影。$\square$

例如 $k=2$ 时，$\mathcal S_2(v\otimes w)=\frac12(v\otimes w+w\otimes v)$。若将二阶张量以系数矩阵表示，这就是 $C\mapsto(C+C^{\mathsf T})/2$，而不是 $(C+C^*)/2$：在复空间中亦然，因子排列也只交换坐标，不作复共轭。

## 141.2 对称张量空间的基与维数

固定 $V$ 的一组基 $e_1,\ldots,e_n$。对每个非负整数向量 $\alpha=(\alpha_1,\ldots,\alpha_n)$ 满足 $\sum_i\alpha_i=k$，取含 $\alpha_i$ 个 $e_i$ 的任意一个纯张量，作对称化得到 $s_\alpha$。由于对全部排列取平均，$s_\alpha$ 与选择的初始排列无关。

**命题 141.2（轨道平均基）。** 向量族 $\{s_\alpha:\sum_i\alpha_i=k\}$ 构成 $\operatorname{Sym}^kV$ 的一组基，因此
$$
\dim\operatorname{Sym}^kV=\binom{n+k-1}{k}.
\tag{141.1}
$$
若原基正交归一，则
$$
\|s_\alpha\|^2=\frac{\alpha_1!\cdots\alpha_n!}{k!},
$$
且不同 $\alpha$ 的 $s_\alpha$ 两两正交。

**证明。** 张量积标准基中，每个基向量由一个长度为 $k$ 的指标序列 $(i_1,\ldots,i_k)$ 决定。因子排列恰将具有相同重数 $\alpha$ 的序列相互转换。因此一个张量对称，当且仅当其系数在每个这样的排列轨道上恒定。每个轨道含有
$$
N_\alpha=\frac{k!}{\alpha_1!\cdots\alpha_n!}
$$
个不同基向量，平均算子作用于其中任意一个基向量都得到这 $N_\alpha$ 个向量的等权平均，即每项系数为 $1/N_\alpha$ 的 $s_\alpha$。由于不同轨道没有公共基向量，所得向量相互独立；又由轨道系数恒定性可知它们张成全部对称张量。满足 $\sum_i\alpha_i=k$ 的非负整数解个数由隔板法计数得到 $\binom{n+k-1}{k}$，故 (141.1) 成立。若原基正交归一，则普通张量基也正交归一，$N_\alpha$ 个互相正交单位向量的平均范数平方为 $N_\alpha/N_\alpha^2=1/N_\alpha$，不同轨道的支撑不相交，因此互相正交。$\square$

## 141.3 对称张量与齐次多项式的线性同构

固定前述基，将张量 $C$ 的坐标记为 $C_{i_1,\ldots,i_k}$。定义坐标多项式
$$
p_C(x_1,\ldots,x_n)=
\sum_{i_1,\ldots,i_k=1}^n C_{i_1,\ldots,i_k}
x_{i_1}\cdots x_{i_k}.
\tag{141.2}
$$
这是形式上的 $k$ 次齐次多项式，复系数的情况也不使用共轭坐标。在固定坐标下，它是对应多线性形式在对角参数 $(x,\ldots,x)$ 上的取值。

置换同一个单项式中的变量因子不改变其乘积，故 $p_{P_\pi C}=p_C$，进而 $p_{\mathcal S_k C}=p_C$。对于上节的轨道平均基，$p_{s_\alpha}(x)=x_1^{\alpha_1}\cdots x_n^{\alpha_n}$，因为同一轨道的所有项都给出相同单项式，且平均系数之和为一。因此 (141.2) 限制到对称张量空间后，将一组基一一映为齐次多项式空间的单项式基，故为线性同构。

这里通过一组选定的坐标基将张量坐标识别为多项式系数。若不选定坐标，更自然的内在对应是 $V^*$ 的对称张量与 $V$ 上的齐次多项式，不应无条件地将 $V$ 与其对偶空间认作同一个对象。

## 141.4 极化恒等式与纯幂张成

设 $F:V^k\to\mathbb F$ 为对称 $k$ 线性形式，其中 $\mathbb F=\mathbb R$ 或 $\mathbb C$。定义其对角齐次函数 $P(x)=F(x,\ldots,x)$。

**定理 141.3（极化恒等式）。** 对任意 $x_1,\ldots,x_k\in V$，
$$
F(x_1,\ldots,x_k)
=\frac1{2^k k!}
\sum_{\epsilon_1,\ldots,\epsilon_k\in\{-1,1\}}
\left(\prod_{i=1}^k\epsilon_i\right)
P\!\left(\sum_{i=1}^k\epsilon_i x_i\right).
\tag{141.3}
$$

**证明。** 将右侧中的 $P$ 通过多线性展开。每项形如 $F(x_{i_1},\ldots,x_{i_k})$，且带有乘积 $\epsilon_{i_1}\cdots\epsilon_{i_k}$。再乘求和式外部的 $\prod_i\epsilon_i$。若某个指标 $h$ 在 $(i_1,\ldots,i_k)$ 中出现次数为 $c_h$，则该指标所贡献的符号幂为 $\epsilon_h^{c_h+1}$。对 $\epsilon_h=\pm1$ 求和，只有 $c_h+1$ 为偶数时相应符号和才非零，即 $c_h$ 必为奇数。因此每个 $c_h\ge1$，而 $\sum_hc_h=k$，故必有每个 $c_h=1$。符号求和系数非零的各项恰是 $k!$ 个指标排列，因对称性其多线性形式值相同，符号求和各贡献 $2^k$。除以 $2^kk!$ 得所述公式。$\square$

由此若两个对称多线性形式的对角函数一致，则形式本身一致。并且同样的多线性展开可直接用于取值为张量的对称形式 $(x_1,\ldots,x_k)\mapsto\mathcal S_k(x_1\otimes\cdots\otimes x_k)$，此形式的对角值为 $x^{\otimes k}$。因此每个对称化纯张量都是若干纯幂张量的线性组合。因为对称化纯张量张成 $\operatorname{Sym}^kV$，得到纯幂 $\{x^{\otimes k}:x\in V\}$ 的张成空间恰是整个对称张量空间。这仅为线性张成结论；并非所有对称张量都单独等于某个纯幂。

## 习题

<div data-mb-exercise="ch141-ex01">

**141.1** 在二维实空间中，对 $k=3$ 写出对应于全部次数向量 $\alpha$ 的对称轨道平均基，求空间维数，并计算基中含两次 $e_1$、一次 $e_2$ 的向量范数平方（原基正交归一）。

</div>

<div data-mb-exercise="ch141-ex02">

**141.2** 对一个二阶复张量，其坐标矩阵为 $\begin{pmatrix}1&i\\0&2\end{pmatrix}$，求完全对称部分与其对应二次齐次多项式，验证它不是通常的 Hermitian 部分。

</div>

<div data-mb-exercise="ch141-ex03">

**141.3** 在 $\mathbb R^2$ 中，求对应于齐次多项式 $2x_1^3+3x_1x_2^2$ 的对称张量在轨道平均基下的表达，并列出其非零普通张量坐标。

</div>

<div data-mb-exercise="ch141-ex04">

**141.4** 将极化恒等式应用于对称双线性形式，推出 $F(x,y)=\frac14(P(x+y)-P(x-y))$。对二次函数 $P(s,t)=s^2+2st+3t^2$，求相应的 $F(e_1,e_2)$。

</div>

<div data-mb-exercise="ch141-ex05">

**141.5** 证明对任意 $x,y\in V$，有 $\mathcal S_2(x\otimes y)=\frac14((x+y)^{\otimes2}-(x-y)^{\otimes2})$，并用此恒等式说明所有对称二阶张量由纯幂张量张成。

</div>
