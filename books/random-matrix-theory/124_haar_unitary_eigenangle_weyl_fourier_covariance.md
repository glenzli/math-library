# 第一百二十四章　Haar 酉矩阵的特征角：Weyl 体积与 Fourier 迹方差

第十三章已经从圆上的 Fourier 投影核读出了窗口计数的对数方差。本章说明这种有限圆核正是 Haar 酉矩阵的特征角谱，而不是一个仅仅形式相似的点过程。通过酉群上的不变体积，直接得到圆形酉系综的联合密度；再利用 Fourier 正交性，求出任意阶酉矩阵幂迹的精确二阶协方差与一般圆周线性统计的方差公式。

## 124.1　从不变度量求特征角 Jacobian

令 $U$ 按酉群 $\mathrm U(N)$ 的归一化 Haar 概率测度分布。其特征值均为单位圆上的点 $e^{i\theta_j}$，可取 $\theta_j\in[0,2\pi)$。对于任意确定 $V\in\mathrm U(N)$，$VU$ 与 $UV$ 的分布均同于 $U$。此双侧不变性可在适当的不变体积中体现。

**定理 124.1（CUE 特征角密度）。** 为这些特征角作独立均匀的无序标号，其对 $\prod_{j=1}^N d\theta_j/(2\pi)$ 的联合概率密度为
$$
\frac1{N!}\prod_{1\le j<k\le N}|e^{i\theta_j}-e^{i\theta_k}|^2.
\tag{124.1}
$$

**证明。** 在 $\mathrm U(N)$ 上取双侧不变的 Riemannian 度量 $\|dU\|^2=\operatorname{Tr}(dU^*dU)$。左乘和右乘酉矩阵是这一度量的等距变换，故其归一化体积既左不变又右不变；由 Haar 概率测度的唯一性，它正是所需测度。

重复特征值的矩阵集合体积为零。事实上，对任一种重数配置 $m_1+\cdots+m_\ell=N$（$\ell<N$），此类矩阵可由 $\ell$ 个角及商流形 $\mathrm U(N)/\prod_{j=1}^\ell\mathrm U(m_j)$ 光滑参数化，其总实维数为 $\ell+N^2-\sum_j m_j^2<N^2$。低维光滑参数域的像对 $N^2$ 维体积为零，这可由局部 Lipschitz 图的细分覆盖看出；这里只需有限种重数配置。所以以下只需计算特征值互不相同的局部坐标。

写 $U=VDV^*$，$D=\operatorname{diag}(e^{i\theta_1},\ldots,e^{i\theta_N})$，令 $K=V^*dV$，它为反 Hermitian 矩阵。微分得
$$
V^*dU V=dD+[K,D].
$$
这里 $dD_{jj}=i e^{i\theta_j}d\theta_j$；非对角位置 $j,k$ 的微分为 $K_{jk}(e^{i\theta_k}-e^{i\theta_j})$。因为对角与非对角正交，且 $K_{kj}=-\overline{K_{jk}}$，从而
$$
\|dU\|^2=\sum_j(d\theta_j)^2+
2\sum_{j<k}|e^{i\theta_j}-e^{i\theta_k}|^2 |K_{jk}|^2.
$$
在特征向量坐标中，$V$ 的对角相位对 $VDV^*$ 没有影响，故其真正变量来自旗流形 $\mathrm U(N)/\mathrm U(1)^N$。该商的局部度量可由非对角 $2\sum_{j<k}|K_{jk}|^2$ 给出；每对 $j,k$ 含两个实方向，而谱映射将这两个长度坐标同时放缩 $|e^{i\theta_j}-e^{i\theta_k}|$。因此体积 Jacobian 正比于
$$
\prod_{j<k}|e^{i\theta_j}-e^{i\theta_k}|^2 .
$$
角度方向本身没有额外因子，旗流形的体积与角度无关。对互不相同的角，坐标的剩余全局歧义只是排列；采用无序标号后由整体归一化确定常数。

令 $z_i=e^{i\theta_i}$，用 Vandermonde 行列式恒等式
$\det(z_i^{j-1})=\prod_{i<j}(z_j-z_i)$。由于 $\int e^{ik\theta}d\theta/(2\pi)=\mathbf1_{\{k=0\}}$，展开该行列式及其共轭，正交性使配对的两个排列必须相同，每个幸存项为一，共 $N!$ 项。因此所求角度密度以 $1/N!$ 归一化，得到 (124.1)。证毕。

$N=1$ 时该密度为单点的均匀圆周分布。$N>1$ 时 Vandermonde 平方使邻近特征角出现二次排斥，这与将 $N$ 个角独立均匀采样有本质区别。

## 124.2　从联合密度识别圆形投影核

采用圆周上的归一化测度 $d\lambda(\theta)=d\theta/(2\pi)$，令
$$
K_N(\theta,\phi)=\sum_{j=0}^{N-1}e^{ij(\theta-\phi)}.
$$
这是从所有 Fourier 模式中选取 $0,\ldots,N-1$ 次模式的正交投影核。

**命题 124.2（圆形酉系综的行列式相关函数）。** 对 Haar 酉矩阵的特征角点过程，其 $r$ 点相关函数为 $\det[K_N(\theta_i,\theta_j)]_{1\le i,j\le r}$，$1\le r\le N$。特别地，
$$
\rho_1(\theta)=N,\qquad
\rho_2(\theta,\phi)=N^2-|K_N(\theta,\phi)|^2 .
\tag{124.2}
$$
当 $N=1$，二点相关函数为零，此式也成立。

**证明。** 当 $r=N$，行列式正是 Fourier Vandermonde 行列式与其共轭之积，所以 (124.1) 可写成 $N!^{-1}\det K_N$。由于投影性质
$$
\int K_N(\theta,\eta)K_N(\eta,\phi)d\lambda(\eta)=K_N(\theta,\phi),
\qquad \int K_N(\eta,\eta)d\lambda(\eta)=N,
$$
可逐次积分行列式最后一个变量：若行列式大小为 $r$，展开为排列循环乘积；最后变量与自己成单点循环的项积分给 $N$ 倍大小 $r-1$ 行列式，其所在循环长度至少二时，积分将前后两个核合为一个核，等价于将该变量从循环中删除。对每个大小 $r-1$ 的排列可在其任一 $r-1$ 个箭头处插入这个新变量，每次插入使排列符号反号。因此积分合计为 $(N-r+1)$ 倍大小 $r-1$ 行列式。重复此步骤并结合相关函数定义的阶乘系数，得到所述 $r$ 点相关函数。两条特殊公式由一阶和二阶行列式展开。证毕。

将第十三章的长度 $N$ 圆周坐标写作 $t=N\theta/(2\pi)$，若 $N$ 为奇数，中心化 Fourier 模式只与这里核相差一项 $e^{im(\theta-\phi)}$ 的酉相位因子和相对测度的缩放。行列式中相位在各行列恰好抵消。因此第十三章研究的点过程确实等价于该圆形酉系综在平均间距一单位下的谱过程。

## 124.3　矩阵幂迹的精确协方差

对正整数 $k$ 定义幂迹 $p_k(U)=\operatorname{Tr}(U^k)=\sum_j e^{ik\theta_j}$（这里使用未归一化迹）。

**定理 124.3（CUE 幂迹二阶矩）。** 对任意 $k,\ell\ge1$，
$$
\mathbb E p_k(U)=0,\qquad
\mathbb E[p_k(U)\overline{p_\ell(U)}]=\delta_{k\ell}\min(k,N),\qquad
\mathbb E[p_k(U)p_\ell(U)]=0 .
\tag{124.3}
$$

**证明。** Haar 不变性使 $e^{it}U$ 与 $U$ 同分布，所以 $p_k$ 乘 $e^{ikt}$ 后分布不变。由于 $p_k$ 有界，取期待即得其均值零；同理 $\mathbb E(p_kp_\ell)$ 乘 $e^{i(k+\ell)t}$ 仍不变，故为零。对带共轭的积，区分同一谱点与不同谱点，利用 (124.2)，
$$
\begin{aligned}
\mathbb E[p_k\overline{p_\ell}]
&=N\int e^{i(k-\ell)\theta}d\lambda(\theta)
+\iint e^{ik\theta-i\ell\phi}
(N^2-|K_N(\theta,\phi)|^2)d\lambda(\theta)d\lambda(\phi).
\end{aligned}
$$
常数 $N^2$ 的积分为零。展开 $|K_N(\theta,\phi)|^2=\sum_{a,b=0}^{N-1}e^{i(a-b)(\theta-\phi)}$；两角的 Fourier 正交性要求 $k+a-b=0,\ \ell+a-b=0$ 才有非零积分。因此仅在 $k=\ell$ 时有贡献，而满足 $b-a=k$ 的整数对恰有 $(N-k)_+$ 个。得到 $\delta_{k\ell}(N-(N-k)_+)=\delta_{k\ell}\min(k,N)$。证毕。

这表明在固定阶数时，幂迹的方差为其阶数，而不是环境维数；阶数超过维数后方差饱和为 $N$。零协方差本身不等于独立性，下一章会通过 Schur 多项式证明固定若干阶矩阵幂迹在大维数下真的呈现独立复高斯极限。

## 124.4　一般 Fourier 线性统计的方差

对圆周实值函数 $f\in L^2(d\lambda)$，令
$$
L_N(f)=\sum_{j=1}^N f(\theta_j),\qquad
\widehat f(k)=\int f(\theta)e^{-ik\theta}\,d\lambda(\theta),\quad k\in\mathbb Z.
$$

**推论 124.4（精确 Fourier 方差公式）。** 有
$$
\mathbb E L_N(f)=N\widehat f(0),\qquad
\operatorname{Var}(L_N(f))=
\sum_{k\in\mathbb Z}\min(|k|,N)|\widehat f(k)|^2.
\tag{124.4}
$$
若 $\sum_{k\in\mathbb Z}|k||\widehat f(k)|^2<\infty$，则其方差当 $N\to\infty$ 收敛至这一个有限和式。

**证明。** 对有限实三角多项式，$L_N(f)=N\widehat f(0)+\sum_{k\ne0}\widehat f(k)p_k$，其中负频率 $p_{-k}=\overline{p_k}$，实值函数满足 $\widehat f(-k)=\overline{\widehat f(k)}$。从定理 124.3 立即得到期望与方差公式。对任意 $L^2$ 实函数，取其有限 Fourier 截断 $f_M$ 在 $L^2$ 中收敛到它。有限 $N$ 下由 Cauchy–Schwarz 及一阶相关函数，
$$
\mathbb E|L_N(f-f_M)|^2
\le N\,\mathbb E\sum_j |(f-f_M)(\theta_j)|^2
=N^2\|f-f_M\|_{L^2}^2\to0.
$$
所以期望、方差也收敛。右边 Fourier 和式按 Parseval 有界于 $N\|f\|_{L^2}^2$，从有限截断取极限即得 (124.4)。最后关于 $N$，每项 $\min(|k|,N)$ 单调趋向 $|k|$，由单调收敛得到所述方差极限。证毕。

该正则性是圆周 $H^{1/2}$ 半范数有限的条件；具有跳跃的窗口指示函数通常不满足它，因此第十三章研究的计数方差会出现对数增长，而非这里所描述的有界方差。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十四章)

<div data-mb-exercise="ch124-ex01">

**习题 124.1。** 取 $N=2$，由 (124.1) 写出两个特征角的无序联合密度，计算其角差模 $2\pi$ 的概率密度，并和两个独立均匀角比较。

</div>

<div data-mb-exercise="ch124-ex02">

**习题 124.2。** 对 $N=3$，计算 $p_1,p_2,p_5$ 的二阶绝对矩及它们之间的协方差，并说明为什么还不能凭此断言三者独立。

</div>

<div data-mb-exercise="ch124-ex03">

**习题 124.3。** 若 $f(\theta)=2\cos\theta+3\sin(2\theta)$，求其 Haar 酉特征角线性统计的均值与关于任意正整数 $N$ 的精确方差。

</div>

<div data-mb-exercise="ch124-ex04">

**习题 124.4。** 在 $N=1$ 时核对 (124.4) 退化为均匀圆周单点随机变量 $f(\theta)$ 的经典 Fourier 方差公式。

</div>

<div data-mb-exercise="ch124-ex05">

**习题 124.5。** 考虑实函数 $f(\theta)=\sum_{k=1}^{\infty}k^{-2}\cos(k\theta)$，求线性统计方差的极限，并给出有限 $N$ 方差与极限之差的一个趋零上界。

</div>
