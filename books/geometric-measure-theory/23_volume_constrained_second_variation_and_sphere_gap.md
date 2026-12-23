# 第二十三章　定体积第二变分与球面的尖锐谱隙

常平均曲率让周长的一阶变化在定体积方向上消失，剩下的问题是判断曲面究竟向哪边弯下去。直接对一个法向扰动求二阶导时，面积和体积都出现路径的加速度；恰当减去体积项后，这部分信息应当消失。我们用管状坐标证明这个消去，再把球面的二次型按球谐次数分开。平移真的不改变面积，排除平移后则有一个严格而可计算的下界。

## 23.1　法向图的两种 Jacobian

沿用第二十二章的外法向 $\nu$、$B=d\nu|_{T\Sigma}$ 与 $H=\operatorname{tr}B$。记 $|B|^2=\operatorname{tr}B^2$。形算子对诱导度量自伴：局部参数 $\varphi$ 下，从 $\langle\nu,\partial_j\varphi\rangle=0$ 求导得到 $\langle\partial_i\nu,\partial_j\varphi\rangle=-\langle\nu,\partial_{ij}\varphi\rangle$，右侧关于两个指标对称。对 $C^1$ 小的高度 $h:\Sigma\to\mathbb R$，映射 $\Psi_h(p)=p+h(p)\nu(p)$ 的切导数为
$$
D\Psi_h(v)=(I+hB)v+(dh)(v)\nu .
$$
两项分别在切与法方向，故 Gram 矩阵等于 $(I+hB)^2+\nabla_\Sigma h\otimes\nabla_\Sigma h$。提出 $(I+hB)$ 的两个因子，再用 $\det(I+a\otimes a)=1+|a|^2$（沿 $a$ 及其正交补取基），得到法向图的面积倍率
$$
\det(I+hB)
\sqrt{1+\big|(I+hB)^{-1}\nabla_\Sigma h\big|^2}.
\tag{23.1}
$$
这里取 $h$ 足够小，所有 $1+h\kappa_i>0$，所以不必为行列式再取绝对值。管状坐标 $(p,s)\mapsto p+s\nu(p)$ 的切方向矩阵是 $I+sB$、法方向导数是 $\nu$，所以体积变化为
$$
V(E_h)-V(E)=\int_\Sigma\int_0^{h(p)}\det(I+sB)\,ds\,dA.
\tag{23.2}
$$
当 $h(p)<0$，内层积分是带符号的，确实把那一薄层从体积扣去。与 (23.1) 不同，管状体积不含 $\nabla h$；它逐条法线数被加入或删去的层。

## 23.2　怎样正确地减掉体积约束

设光滑法向图路径满足 $h_t=t f+\tfrac12t^2g+o(t^2)$，余项在 $C^1(\Sigma)$ 中，$g$ 为路径二阶法向高度。利用自伴矩阵的特征值乘积，$\det(I+hB)=1+hH+\tfrac12h^2(H^2-|B|^2)+O(h^3)$；平方根展开给 $1+\tfrac12t^2|\nabla_\Sigma f|^2+o(t^2)$。代入上述公式，得到
$$
\begin{aligned}
P''(0)&=\int_\Sigma\big(Hg+(H^2-|B|^2)f^2+|\nabla_\Sigma f|^2\big)\,dA,\\
V''(0)&=\int_\Sigma\big(g+Hf^2\big)\,dA.
\end{aligned}
\tag{23.3}
$$
积分与二阶求导相容，因为展开在紧曲面上一致。单独的 $P''(0)$ 既依赖曲率又依赖 $g$。如果只要求 $V'(0)=0$，式 (23.3) 第二行未必为零；以这种路径的 $P''(0)$ 直接判断定体积极小性，可能得到不同答案。

**定理 23.1（约束二次型）。** 设 $\Sigma$ 是常平均曲率 $H\equiv H_0$ 的闭光滑边界。沿精确保体积且法向初速度为 $f$ 的法向图路径，周长二阶导数等于
$$
Q_\Sigma(f)=\int_\Sigma\big(|\nabla_\Sigma f|^2-|B|^2f^2\big)\,dA,
\qquad \int_\Sigma f\,dA=0 .
\tag{23.4}
$$

**证明。** 用 (23.3) 作 $P''(0)-H_0V''(0)$：$g$ 的两个系数相同，$H^2 f^2$ 也与 $H_0 Hf^2$ 相消，剩下 (23.4)。精确保体积时 $V''(0)=0$，故所得就是 $P''(0)$。反过来，第二十二章的隐函数构造说明每个均值为零的光滑 $f$ 都来自一条精确保体积路径，因而没有遗漏约束允许的方向。$\square$

举例，两颗相同半径的球组成的边界上取 $f=1$ 和 $f=-1$，分别常值在两个分支。它的平均为零，切向梯度为零，而 $|B|^2=(d-1)/R^2>0$，故 $Q_\Sigma(f)<0$。它复现了第 22 章体积转移的下降，不需要对单个分支施加额外约束。

## 23.3　球谐为何把平移同其他方向分开

取 $\Sigma=S_R^{d-1}$。各曲率均为 $1/R$，故二次型为
$$
Q_\Sigma(f)=\int_\Sigma|\nabla_\Sigma f|^2\,dA
             -\frac{d-1}{R^2}\int_\Sigma f^2\,dA .
\tag{23.5}
$$
以下给出所需的球谐分解。对 $\mathbb R^d$ 上次数 $\ell$ 的齐次调和多项式，以极坐标写成 $r^\ell Y(\theta)$。极坐标体积密度 $r^{d-1}$、角向度量的因子 $r^2$ 给
$$
\Delta=\partial_r^2+\frac{d-1}{r}\partial_r+\frac{1}{r^2}\Delta_{S^{d-1}}.
$$
因此 $Y$ 是 $-\Delta_{S^{d-1}}$ 的特征函数，特征值 $\ell(\ell+d-2)$；在半径 $R$ 球面上除去 $R^2$。不同次数由分部积分正交，因为特征值严格递增。

这些函数张成 $L^2$ 的原因可从多项式看出。记 $P_\ell$ 为齐次 $\ell$ 次多项式，$\mathcal H_\ell$ 为其中的调和子空间。由上面的极坐标公式，若 $u\in\mathcal H_s$、$j\ge1$，则
$$
\Delta\big(|x|^{2j}u\big)=2j(2s+2j+d-2)|x|^{2j-2}u.
$$
从低次数归纳：将 $\Delta p\in P_{\ell-2}$ 按已经得到的分解写成 $\sum_j|x|^{2j}u_j$，用上式逐项找一个额外含 $|x|^2$ 的原像，再从 $p$ 减去该原像，余项调和。这给 $P_\ell=\mathcal H_\ell+|x|^2P_{\ell-2}$。限制到球面后，$|x|^2=R^2$，所以所有多项式限制都是有限球谐之和。坐标多项式限制分点且含常数，由 Stone–Weierstrass 稠密于连续函数，进而稠密于 $L^2$。极坐标计算亦可与 [MIT 微分几何讲义的球谐小节](https://www.mit.edu/~anser/files/18_965.pdf#page=56) 对照，注意该处维数记号以球面的维数为准。

写 $f=\sum_{\ell\ge0}f_\ell$ 为正交展开。对光滑 $f$，由分部积分可知 $-\Delta_\Sigma f$ 的 $\ell$ 次分量是 $\lambda_\ell f_\ell$，其中 $\lambda_\ell=\ell(\ell+d-2)/R^2$。Parseval 因此给 $\int|\nabla f|^2=\sum_\ell\lambda_\ell\|f_\ell\|_2^2$（也可从 $f$ 与 $-\Delta_\Sigma f$ 的内积直接推出）。均值为零消去 $\ell=0$，于是
$$
Q_\Sigma(f)=\sum_{\ell\ge1}
\frac{\ell(\ell+d-2)-(d-1)}{R^2}\|f_\ell\|_2^2 .
\tag{23.6}
$$
一次齐次调和多项式就是线性函数，其限制由 $\nu\cdot a$（常向量 $a$）给出，恰是平移初速度的法向分量。因此零空间只有平移方向。若进一步与所有这些一次模式正交，最低剩余次数为二，$\lambda_2=2d/R^2$，从而
$$
Q_\Sigma(f)\ge\frac{d+1}{R^2}\,\|f\|_2^2.
\tag{23.7}
$$
任一非零二次球谐即可取等，系数不能增大。这里证的是光滑定体积变化的**第二变分**和去平移后的尖锐谱隙，不是任意有限周长集合的定量等周不等式。

## 习题

[查看本章题解](SOLUTIONS.md#第二十三章)

<div data-mb-exercise="ch23-ex01">

**练习 23.1。** 取球面上的高度 $h_t=tf$，其中 $f$ 为常数。令半径变为 $R+tf$，直接计算 $P''(0),V''(0)$，并用 (23.3) 比较。说明 $f\ne0$ 时为何不能用 (23.4) 把它当作定体积方向。

</div>

<div data-mb-exercise="ch23-ex02">

**练习 23.2。** 对半径 $R$ 的球作平移 $ta$，把移动后的球面写成原球面的法向图。求对应的 $f,g$，并核对 $V''(0)=0$ 与 $Q_\Sigma(f)=0$。

</div>

<div data-mb-exercise="ch23-ex03">

**练习 23.3。** 在球面上取 $f(p)=(p_1^2-p_2^2)/R^2$。解释它为何取到 (23.7) 的等号。再用坐标的四阶矩把 $Q_\Sigma(f)$ 写成球面面积的倍数。

</div>

<div data-mb-exercise="ch23-ex04">

**练习 23.4。** 在球面上取一个不恒为零且均值为零的光滑 $f$，用高度 $h_t=tf+c(t)$ 精确保体积，其中 $c(0)=0$ 且 $c(t)$ 不依赖于位置。求 $c'(0),c''(0)$，并判断仅用 $h_t=tf$ 的体积误差一阶、二阶各怎样。

</div>

<div data-mb-exercise="ch23-ex05">

**练习 23.5。** 在 $\mathbb R^2$ 的半径 $R$ 圆上，令 $f(\theta)=a\cos\theta+b\sin\theta+c\cos3\theta$。直接计算 (23.5)，比较平移项与三次模式的结果。

</div>
