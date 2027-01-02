# 第五十八章　重 Steklov 特征值的一阶分裂

重特征值的形状变分一般会导致谱簇在一阶上的分裂。以圆周正弦与余弦模式为例，改变边界形状后，仅研究预先选定的一组基函数不能确定有序特征值的变化。本章将一阶分裂化为原特征空间上的实对称矩阵特征值问题，并说明其与原基底选择无关。

## 58.1 固定 Hilbert 空间中的紧自伴算子

继续使用第五十六章的区域变形与拉回型 $a_t,b_t$，并在 $H=H^1(D)$ 上固定内积
$$
 \langle v,w\rangle_H=a_0(v,w)+b_0(v,w).
$$
由 (54.1)，这给出等价的 Hilbert 范数。在此内积下，以 $A_t,B_t$ 分别表示 $a_t,b_t$ 的 Riesz 算子，即 $\langle A_t v,w\rangle_H=a_t(v,w)$ 及 $\langle B_t v,w\rangle_H=b_t(v,w)$。它们为有界自伴算子，且 $B_t$ 紧，因为 $H$ 到边界 $L^2$ 的迹是紧映射，$b_t$ 只是用光滑正密度重新给边界 $L^2$ 配对。拉回系数的光滑性使 $A_t,B_t$ 在算子范数下 $C^1$。

令 $G_t=A_t+B_t$。$G_0=I$，故对足够小的 $|t|$，$G_t$ 一致正定且 $\|G_t-I\|<1$。用 $(1+x)^{-1/2}$ 的二项级数在 $G_t-I$ 上求和，定义自伴的 $G_t^{-1/2}$；级数绝对范数收敛，平方后乘 $G_t$ 得到 $I$，由此也有逆 $G_t^{1/2}$。定义

在足够小的闭时间区间内可取 $\|G_t-I\|\le r_0<1$，二项级数及其逐项导数均由绝对收敛的标量级数控制，故 $G_t^{-1/2}$ 在算子范数下为 $C^1$。由谱定理，级数对应正的平方根逆。
$$
 K_t=G_t^{-1/2}B_tG_t^{-1/2}.
$$
它是固定 Hilbert 内积下的紧、非负、自伴算子。若 $(A_t-s B_t)u_t=0$ 且 $b_t(u_t,u_t)>0$，则 $w_t=G_t^{1/2}u_t$ 满足 $K_tw_t=(1+s)^{-1}w_t$。反之，对 $K_t$ 的正特征值 $\lambda_t$，令 $u_t=G_t^{-1/2}w_t$，还原出弱 Steklov 方程；以零迹函数测试得到调和性，对应特征值为 $s=\lambda_t^{-1}-1$。因此 $K_t$ 的非零谱仅能在零点聚积，而有限 Steklov 特征值对应远离零点的谱簇。

由于 $0\le B_t\le G_t$（$A_t\ge0$），有 $0\le K_t\le I$，所以正特征值 $\lambda_t$ 对应非负的 $s$。相应还原的 $u_t$ 不能具有零迹。

## 58.2 特征空间上的一阶分裂矩阵

设 $\sigma>0$ 在 $t=0$ 的有序 Steklov 谱中占据 $\sigma_k,\ldots,\sigma_{k+m-1}$，重数 $m$，用 $u_1,\ldots,u_m$ 表示这个特征空间内一组边界 $b_0$ 正交规范的调和函数。定义实对称矩阵
$$
 C_{ij}=a'_0(u_i,u_j)-\sigma b'_0(u_i,u_j),\qquad 1\le i,j\le m.
 \tag{58.1}
$$
记矩阵按升序的特征值为 $\gamma_1\le\cdots\le\gamma_m$。则对 $1\le i\le m$，
$$
 \begin{aligned}
 \lim_{t\downarrow0}\frac{\sigma_{k+i-1}(t)-\sigma}{t}&=\gamma_i,\\
 \lim_{t\uparrow0}\frac{\sigma_{k+i-1}(t)-\sigma}{t}&=\gamma_{m+1-i}.
 \end{aligned}
 \tag{58.2}
$$
沿负时间方向趋于零时，斜率的排序反转。结论仅要求型具有一阶展开，不要求在重特征值附近选取光滑的特征函数分支。

**证明。** 记 $\lambda=(1+\sigma)^{-1}$，令 $P$ 为 $K_0$ 的 $\lambda$ 特征空间 $\mathcal E$ 的正交投影。二项级数给 $G_t^{-1/2}=I-\tfrac12tG'_0+o(|t|)$，故
$$
 K'_0=B'_0-\tfrac12(G'_0 B_0+B_0G'_0).
$$
对任一归一向量，$K_t,K_0$ 的 Rayleigh 商之差绝对值不大于 $\|K_t-K_0\|$。对紧正算子取其谱的最大最小式，可知有序对应的 $\lambda_\ell(t)$ 与 $\lambda_\ell(0)$ 相差 $O(|t|)$。由于 $\lambda>0$ 是离散谱点，邻近谱隙保证这里恰跟踪 $m$ 个值。

对紧非负自伴算子，按降序数正特征值并计重数；其第 $j$ 个 Rayleigh 极大极小值在算子范数扰动下至多变化该范数。由于 $\lambda>0$，所讨论的有限谱簇与其余谱及零点相隔正距离。

取簇内任一归一特征向量 $w_t$，分解为 $y_t+x_t$，其中 $y_t=P w_t$、$x_t=(I-P)w_t$。把特征方程在 $\mathcal E^\perp$ 上投影，得
$$
 (K_0-\lambda I)x_t=(\lambda_t-\lambda)x_t-(I-P)(K_t-K_0)w_t.
$$
左侧算子在 $\mathcal E^\perp$ 上有有界逆，右侧范数是 $O(|t|)$（$x_t$ 范数至多 $1$），所以 $x_t=O(|t|)$。再投影到 $\mathcal E$ 并用 $K_t=K_0+tK'_0+o(|t|)$，得
$$
 \frac{\lambda_t-\lambda}{t}\,y_t=P K'_0 y_t+o(1).
 \tag{58.3}
$$
对簇内全部 $m$ 个正交规范的 $w_t$ 作同样处理。取任意从一侧趋于零的序列，再取子列，使各个 $y_t$ 在有限维 $\mathcal E$ 中收敛且相应差商收敛。由 $x_t\to0$，极限向量构成正交规范基，(58.3) 表明斜率极限恰为 $P K'_0|_{\mathcal E}$ 的全部特征值（计重数）。依相应单侧的差商顺序排列后，各收敛子列的极限相同，故原差商序列收敛。

这里的 $o(1)$ 可在该簇的归一特征向量上统一估计，因为 $K_t$ 的展开在算子范数下成立、横向分量的逆估计也统一。取极限后得到整个原特征空间的一组正交规范基，因此所得斜率按重数穷尽压缩算子的谱，不能只从单个向量的 Rayleigh 商判断分裂。

在 $\mathcal E$ 中，$e_i=\sqrt{\lambda}\,u_i$ 为 $\langle\cdot,\cdot\rangle_H$ 正交规范基；因为 $K_0=B_0$，压缩的矩阵元为
$$
 \langle K'_0 e_i,e_j\rangle_H
  =\lambda b'_0(u_i,u_j)-\lambda^2(a'_0+b'_0)(u_i,u_j)
  =-\lambda^2 C_{ij}.
$$
从 $s=\lambda_t^{-1}-1$ 求差商又乘 $-\lambda^{-2}$，所以原 Steklov 簇的斜率正是矩阵 $C$ 的谱。对 $t>0$，有序的原谱差商仍按升序；对 $t<0$ 则反向，恰得 (58.2)。

设 $z_i=\operatorname{Tr}u_i$。上一章将 $a'_0(u,u)-\sigma b'_0(u,u)$ 化为边界积分，仅使用 $L_fu=0$、$\partial_\nu u=\sigma\operatorname{Tr}u$。该计算适用于原特征空间中的任意线性组合，不依赖于可微的特征分支。由极化可得
$$
 C_{ij}=\int_\Sigma\rho\big[
  \langle\nabla_\Sigma z_i,\nabla_\Sigma z_j\rangle
                          -(\sigma^2+\sigma H_f)z_i z_j
 \big]\,d\sigma_f .
 \tag{58.4}
$$
换用另一组边界正交规范基时，矩阵由正交共轭变换而谱不变。

若新基由原基乘正交矩阵 $O$ 得到，则新矩阵为 $O^{\mathsf T}CO$，故任意单侧有序斜率与基底无关。

## 58.3 积圆筒双重特征值的分裂

在无权圆筒 $(0,a)\times S_r^1$ 上，假设 $x=a/(2r)$ 满足 $x\tanh x<1$。由 (55.6)，首个正值 $\sigma=r^{-1}\tanh x$ 来自圆周的同号端面模式，恰有重数 $2$。设 $A=2\pi r$，在两端都取 $z_1=A^{-1/2}\cos\theta$、$z_2=A^{-1/2}\sin\theta$，这组迹在两端并起来的边界上正交规范。上端面的法向速度令为 $\cos(2\theta)$，下端不动；两端原本的 $H$ 都为零，该变形还满足一阶保体积。

在上端面，$\nabla_\Sigma z_1$ 与 $\nabla_\Sigma z_2$ 的标量切向分量分别为 $-A^{-1/2}r^{-1}\sin\theta$ 与 $A^{-1/2}r^{-1}\cos\theta$。由 $\cos^2\theta=(1+\cos2\theta)/2$、$\sin^2\theta=(1-\cos2\theta)/2$，并用 $\cos2\theta$ 均值为零、平方均值为 $1/2$，(58.4) 给
$$
 C=\begin{pmatrix}-c&0\\0&c\end{pmatrix},
 \qquad c=\tfrac14(r^{-2}+\sigma^2).
$$
交叉项正比于 $\sin2\theta$ 与 $\cos2\theta$ 的乘积积分，因而为零。由 (58.2)，首个正值为 $\sigma_1(t)=\sigma-c|t|+o(|t|)$，该谱簇中第二个值为 $\sigma_2(t)=\sigma+c|t|+o(|t|)$。两个方向上的最低模式可以不同，因此有序谱值不一定具有双侧导数。

## 习题

<div data-mb-exercise="ch58-ex01">

**练习 58.1。** 证明该有序谱簇中每个数在 $t=0$ 都有双侧导数，当且仅当 $C$ 是单位矩阵的标量倍。什么时候这些导数全部为零？

</div>

<div data-mb-exercise="ch58-ex02">

**练习 58.2。** 在无权 Euclidean 区域上，直接从 $a_t,b_t$ 的缩放律计算同心放大时的分裂矩阵；说明这和不要求单重的精确尺度律相符。

</div>

<div data-mb-exercise="ch58-ex03">

**练习 58.3。** 在第 58.3 节的圆筒上，令上端法向速度为 $\cos2\theta$、下端法向速度为 $-\cos2\theta$。计算首个正谱簇的分裂矩阵与有序谱值的一阶变化。

</div>

<div data-mb-exercise="ch58-ex04">

**练习 58.4。** 同一圆筒上改为只移动上端，令上端速度为 $\sin2\theta$。求矩阵、两条斜率及相应的线性组合，核对旋转 $\pi/4$ 后与正文的计算相符。

</div>

<div data-mb-exercise="ch58-ex05">

**练习 58.5。** 固定区域，改权重为 $f+t h$，其中 $h$ 非负、光滑且紧支撑在内部。对任一正 Steklov 谱簇写出一阶矩阵，并证明斜率非正。对于固定的谱簇，能否选出一个这样的 $h$ 使所有斜率都严格为负？

</div>

[查看本章题解](SOLUTIONS.md#第五十八章)
