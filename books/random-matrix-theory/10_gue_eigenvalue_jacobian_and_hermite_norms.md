# 第十章　GUE 的谱坐标与 Hermite 归一化

前面用矩法和矩阵逆的比较，看见随机矩阵的特征值往哪里集中。本章换一个有限维的入口：直接把一张复 Hermitian 矩阵拆成特征值和特征向量，再看 Lebesgue 体积在这次换元下如何改变。两个特征值越接近，沿对应方向转动特征向量所造成的矩阵变化越小；这件事精确给出特征值间距的平方因子。最后用正交多项式算出归一化常数。

## 10.1　矩阵的高斯密度与排序约定

在实向量空间 $\operatorname{Herm}_n$ 上，取密度与
$$
\exp\!\left(-\frac n2\operatorname{Tr}H^2\right)
$$
成正比的概率律，称为本文归一化下的高斯酉系综（GUE）。Lebesgue 测度可用实内积 $\langle H,K\rangle=\operatorname{Tr}(HK)$ 的体积定义；换成对角实坐标和非对角复坐标的实部、虚部，仅改变一个常数。共轭 $H\mapsto UHU^*$ 保持内积和密度。重特征值矩阵是特征多项式判别式为零的集合；该判别式是矩阵实坐标的非零多项式（取互不相同的对角元即可看到），故其 Lebesgue 测度为零。

先在有序开室 $\lambda_1<\cdots<\lambda_n$ 上使用谱坐标。如果随后写整个 $\mathbb R^n$ 上的密度，就表示将这组有序特征值作一次独立均匀重标号，得到对称的联合分布。这两种坐标的归一因子相差 $n!$，不能混用。

## 10.2　为什么每个差值出现两次

令 $\Lambda=\operatorname{diag}(\lambda_1,\ldots,\lambda_n)$。对简单谱，写 $H=U\Lambda U^*$；在排序固定后，$U$ 只差对角相位矩阵。因此参数是有序特征值及一个 $U(n)/U(1)^n$ 的点。这个分解在简单谱部分是光滑的：局部每个单根由隐函数定理光滑给出，对应的谱投影为
$$
\prod_{j\ne i}\frac{H-\lambda_j I}{\lambda_i-\lambda_j},
$$
在任一点附近可从这个投影作用于固定的合适向量后归一，选出局部光滑的单位特征向量。不同局部选择只变相位，故商空间中的参数也光滑。

**定理 10.1（谱坐标的 Jacobian）。** 特征值的对称联合密度与
$$
\Delta(\lambda)^2\prod_{i=1}^n e^{-n\lambda_i^2/2},\qquad
\Delta(\lambda)=\prod_{i<j}(\lambda_j-\lambda_i),
\tag{10.1}
$$
成正比。

**证明。** 在一个角坐标处，借共轭等距性把计算移到 $U=I$。角方向可由反 Hermitian 矩阵 $K$ 的非对角部分表示，因为对角反 Hermitian 方向只改变相位。在此处微分为
$$
\delta H=\operatorname{diag}(\delta\lambda_1,\ldots,\delta\lambda_n)+[K,\Lambda].
$$
对角部分独立于角方向。对每个 $i<j$，非对角坐标满足 $\delta H_{ij}=(\lambda_j-\lambda_i)K_{ij}$。一个 $K_{ij}$ 可独立变化实部、虚部两维，因此这一实二维块的体积因子为 $(\lambda_j-\lambda_i)^2$；实内积中的固定比例只贡献一个与 $\lambda$ 无关的常数。将各块相乘得到 $\Delta(\lambda)^2$。在任意 $U$ 上，酉共轭保持该体积计算，所以相同因子乘上不依赖 $\lambda$ 的角体积。角空间紧，积分去掉它只改变全体常数。最后 $\operatorname{Tr}H^2=\sum_i\lambda_i^2$，故在有序开室得到该式，均匀重标号后在所有排列开室得到同一个对称表达。$\square$

## 10.3　用首一 Hermite 多项式精确归一

记 $w_n(x)=e^{-nx^2/2}$，定义概率论常用的首一 Hermite 多项式
$$
\operatorname{He}_j(u)=(-1)^j e^{u^2/2}\frac{d^j}{du^j}e^{-u^2/2},
\qquad
p_j(x)=n^{-j/2}\operatorname{He}_j(\sqrt n\,x).
$$
反复求导可见 $\operatorname{He}_{j+1}=u\operatorname{He}_j-\operatorname{He}_j'$，故它以 $u^j$ 为首项，对应的 $p_j$ 以 $x^j$ 为首项。把 $\operatorname{He}_j e^{-u^2/2}$ 对一个多项式反复分部积分 $j$ 次，边界项都因高斯衰减而消失。若多项式次数小于 $j$，结果为零；取多项式本身为 $\operatorname{He}_j$，其第 $j$ 阶导数为 $j!$，于是平方范数经换元为
$$
h_j=\int_{\mathbb R}p_j(x)^2 w_n(x)\,dx
=\sqrt{2\pi}\,j!\,n^{-j-1/2}.
\tag{10.2}
$$

**推论 10.2（归一化常数）。** 对称联合密度为
$$
\frac1{\mathcal Z_n}\Delta(\lambda)^2\prod_i w_n(\lambda_i),\qquad
\mathcal Z_n=n!(2\pi)^{n/2}n^{-n^2/2}\prod_{j=0}^{n-1}j! .
\tag{10.3}
$$

**证明。** Vandermonde 行列式 $\det(\lambda_i^{j-1})$ 的第 $j$ 列可以把 $\lambda_i^{j-1}$ 换成 $p_{j-1}(\lambda_i)$：列的变换是对角元全为 $1$ 的三角变换，不改行列式。因此
$$
\int_{\mathbb R^n}\det(p_{j-1}(\lambda_i))^2\prod_i w_n(\lambda_i)\,d\lambda_i
=n!\prod_{j=0}^{n-1}h_j.
$$
展开两个行列式，用逐变量正交性，只在两份展开选择同一个排列时有非零积分。留下 $n!$ 项，符号平方均为 $1$，每项都是各平方范数的乘积。代入 (10.2)，其中 $n$ 的总指数为 $-\sum_{j=0}^{n-1}(j+1/2)=-n^2/2$，即得所述常数。$\square$

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 从矩阵密度读出对角元及非对角元实部、虚部的方差，并由它们直接计算 $\operatorname{Var}(\operatorname{Tr}H)$ 和 $\mathbb E\operatorname{Tr}H^2$。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 令 $n=2$，在排序后取中心 $s=(\lambda_1+\lambda_2)/2$ 与间距 $t=\lambda_2-\lambda_1$。求 $s,t$ 的联合密度，判断是否独立，并算 $\mathbb E t$。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 对 $n=2$，直接用一维高斯矩算 $\mathcal Z_2$，再与 (10.3) 核对；给出有序开室的积分值。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 把 Hermitian 矩阵换成实对称矩阵，把酉共轭换成正交共轭。解释同一 Jacobian 计算中，每个 $\lambda_i-\lambda_j$ 的绝对值为什么只出现一次，不需计算总归一化常数。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 令 $s=\frac1n\sum_i\lambda_i$、$\eta_i=\lambda_i-s$。证明在 GUE 中，$s$ 与零和向量 $(\eta_1,\ldots,\eta_n)$ 独立，并直接由特征值密度求 $s$ 的方差。

</div>
