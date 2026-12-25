# 第一百一十三章　为什么 Kähler Ricci 曲率可以从一个行列式的二阶导数读出

一般黎曼度量的 Ricci 曲率涉及连接系数的空间导数与二次乘积。在 Kähler 几何中，上章得到的混合连接消失关系使许多项被结构性地排除，曲率的类型也受到复结构限制。尤其是 Ricci 张量可以由 Hermitian 矩阵行列式的对数取混合二阶导数表示。这把一项内在几何曲率转化为复微分算子，并为 Kähler–Einstein 方程提供了具体的局部语言。

## 113.1 Kähler 曲率的类型限制

设 $(M^m,J,g)$ 为复维数 $m$ 的 Kähler 流形，使用第112章的复双线性延拓、坐标偏导和 $h_{i\bar j}$ 规范。曲率算子仍采用第十章约定：
$$
 R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_X Z-\nabla_{[X,Y]}Z.
$$
由 $\nabla J=0$ 得 $R(X,Y)JZ=J R(X,Y)Z$，所以曲率算子保持全纯及反全纯方向。更强地，在全纯坐标中，由 (112.6)，$\nabla_i\partial_{\bar k}=0$，所以
$R(\partial_i,\partial_j)\partial_{\bar k}=0$。因为曲率算子对 $g$ 反自伴，若同时对全纯向量 $\partial_k$ 作作用，则它与任意 $\partial_{\bar \ell}$ 的配对等于 $-g(\partial_k,R(\partial_i,\partial_j)\partial_{\bar\ell})=0$；而它本身是全纯向量，故由非退化性也为零。于是
$$
 R(\partial_i,\partial_j)=0,\qquad R(\partial_{\bar i},\partial_{\bar j})=0.
 \tag{113.1}
$$
只余混合类型的曲率算子。用 $\nabla_{\bar j}\partial_k=0$，坐标括号为零，
$$
 \boxed{
 R(\partial_i,\partial_{\bar j})\partial_k
                   =-\sum_\ell(\partial_{\bar j}\Gamma^\ell_{ik})\partial_\ell .
 }
 \tag{113.2}
$$
因此若定义 $R_{i\bar j k\bar l}=g(R(\partial_i,\partial_{\bar j})\partial_k,\partial_{\bar l})$，代入 (112.6) 便得到
$$
 R_{i\bar j k\bar l}
   =-\partial_{\bar j}\partial_i h_{k\bar l}
       +\sum_{p,q}h^{p\bar q}
                     (\partial_i h_{k\bar q})(\partial_{\bar j}h_{p\bar l}).
 \tag{113.3}
$$
具体推导是先给 $h_{\ell\bar l}\Gamma^\ell_{ik}=\partial_i h_{k\bar l}$ 求 $\partial_{\bar j}$，再把 $h$ 自身的导数项移回右端；不必另行选择一种逆矩阵指标 convention。这里的曲率号与前面实黎曼章节相同。

## 113.2 Ricci 张量的行列式公式

Ricci 按第十章定义为映射 $Z\mapsto R(Z,X)Y$ 的实迹；复线性延拓后，可以在 $\partial_i,\partial_{\bar j}$ 构成的复标架中取同一个迹。由类型保持与 (113.1)，当 $X,Y$ 同为全纯型时，$Z$ 若全纯则作用为零，$Z$ 若反全纯则输出为全纯，因而这一映射在对角线上没有贡献。所以 $P_{ij}=0$（记 $P=\operatorname{Ric}$），同理 $P_{\bar i\bar j}=0$。

对于 $P_{i\bar j}$，$Z=\partial_k$ 的作用由 (113.1) 为零；$Z=\partial_{\bar k}$ 的输出是反全纯方向，对 (113.2) 取共轭并换序，
$$
 R(\partial_{\bar k},\partial_i)\partial_{\bar j}
              =-\sum_\ell\partial_i(\overline{\Gamma^\ell_{kj}})
                                                          \partial_{\bar\ell}.
$$
取迹得
$$
 P_{i\bar j}=-\partial_i\sum_k\overline{\Gamma^k_{kj}} .
$$
由联络系数对全纯指标的对称性，$\sum_k\Gamma^k_{jk}=\sum_{k,\ell}h^{k\bar\ell}\partial_j h_{k\bar\ell}$，正是行列式求导 $\partial_j\log\det h$。注意 $\det h$ 是实正函数。因此
$$
 \boxed{P_{i\bar j}=-\partial_i\partial_{\bar j}\log\det(h_{k\bar l}).}
 \tag{113.4}
$$
它不是把所有 Riemann 曲率都由一个行列式给出；这里只进行了 Ricci 的迹缩并。

## 113.3 Ricci 形式为何是闭的全局形式

定义 Ricci 形式 $\rho(X,Y)=P(JX,Y)$。由于 $P$ 对称且仅有混合复坐标分量，它与基本二形式的关系类似，反对称且在复坐标中
$$
 \boxed{\rho=-i\,\partial\bar\partial \log\det h.}
 \tag{113.5}
$$
其中 $\partial$、$\bar\partial$ 是分解外微分的两类分量，$d=\partial+\bar\partial$，在复坐标中直接验证 $\partial^2=\bar\partial^2=0$、$\partial\bar\partial+\bar\partial\partial=0$。因此 $d\rho=0$。

若变换全纯坐标，Hermitian 矩阵按其 Jacobian $A$ 和共轭矩阵变换，行列式乘 $|\det A|^2$。由于 $\det A$ 为非零全纯函数，局部可选光滑全纯对数，因此 $\log|\det A|^2$ 是全纯函数与其共轭之和，混合二阶导数为零。于是 (113.5) 的局部表达式彼此相容：单独的 $\log\det h$ 不是全局标量函数，但其 $\partial\bar\partial$ 给出的二形式是全局对象。

对同一复流形上的两个 Kähler 度量 $g,\widehat g$，以 $h,\widehat h$ 为对应的 Hermitian 矩阵，则行列式比 $\det(\widehat h)/\det(h)$ 在全纯坐标变换下不变，故
$$
 \boxed{\widehat\rho-\rho
       =-i\partial\bar\partial\log\frac{\det\widehat h}{\det h}.}
 \tag{113.6}
$$
若约定 $d^c=i(\bar\partial-\partial)$，对实函数有 $dd^c=2i\partial\bar\partial$。所以 (113.6) 是一个全局恰当实二形式，说明 Ricci 形式的 de Rham 上同调类不随 Kähler 度量改变（在固定复结构的前提下）。这为后续 Kähler–Einstein 方程的整体条件做了准备；它不是任意固定二形式代表都能通过改度量实现的充分条件。

## 113.4 用显式势函数计算 Fubini–Study 度量

在 $\mathbb C^m$ 坐标域中取实函数
$$
 \Phi(z)=\log(1+|z|^2),\qquad |z|^2=\sum_i |z^i|^2 .
$$
定义 Hermitian 矩阵
$$
 h_{i\bar j}=\partial_i\partial_{\bar j}\Phi
        =\frac{\delta_{ij}}{1+|z|^2}
                   -\frac{\bar z^i z^j}{(1+|z|^2)^2}.
 \tag{113.7}
$$
第二项是秩一半正定 Hermitian 矩阵。在 $z\ne0$ 处，它的非零特征方向与其余 $m-1$ 方向分别给 $h$ 的特征值 $1/(1+|z|^2)^2$ 与 $1/(1+|z|^2)$；在 $z=0$ 所有特征值为一。因而 $h>0$，且
$$
 \det h=(1+|z|^2)^{-(m+1)}.
$$
由于是混合二阶偏导构造，普通偏导交换给 (112.5)，即 $\omega=i\partial\bar\partial\Phi$ 闭合。再用 (113.5)，
$$
 \boxed{\rho=(m+1)\omega,\quad \operatorname{Ric}_g=(m+1)g.}
 \tag{113.8}
$$
这个 Kähler–Einstein 系数直接来自行列式幂次。

其全局空间是复射影空间 $\mathbb{CP}^m$。在 $Z^\alpha\ne0$ 的齐次坐标图上，令
$$
 \Phi_\alpha=\log\frac{\sum_{\beta=0}^m|Z^\beta|^2}{|Z^\alpha|^2}.
$$
在该图的仿射坐标中即为 $\log(1+|z|^2)$。两图交集上
$\Phi_\alpha-\Phi_\beta=\log|Z^\beta/Z^\alpha|^2$，而比值是非零全纯函数，故 $\partial\bar\partial(\Phi_\alpha-\Phi_\beta)=0$。因此各图上的基本形式全局拼合为光滑正定 Kähler 形式。这给出 Fubini–Study 度量。对于 $m=1$，我们的规范 $g=2(1+|z|^2)^{-2}(dx^2+dy^2)$ 对应曲率为二的圆球；因此 Einstein 常数 $m+1=2$ 与实二维曲率规范完全一致。有时把 Fubini–Study 度量乘不同的常数，得到不同的 Einstein 常数；不能把那些规范下的系数与 (113.8) 混用。

## 习题

<div data-mb-exercise="ch113-ex01">

**练习 113.1。** 令 $m=1$、$g=e^{2u}(dx^2+dy^2)$。由第112章 $h=e^{2u}/2$ 与 (113.4) 计算 $P_{1\bar1}$，进而得到实 Gaussian 曲率 $K=-e^{-2u}(u_{xx}+u_{yy})$。

</div>

<div data-mb-exercise="ch113-ex02">

**练习 113.2。** 对两个 Kähler 流形的积度量，写出 $h$ 的分块矩阵，并由 (113.5) 证明积的 Ricci 形式是两个因子 Ricci 形式拉回后的和。若两个因子为 Einstein，何时原积度量又是 Einstein？

</div>

<div data-mb-exercise="ch113-ex03">

**练习 113.3。** 在一维复平面中，取 $g=e^{2\operatorname{Re}z}(dx^2+dy^2)$。证明它是平坦 Kähler 度量，但 $\det h$ 函数并非常数；这如何与 (113.4) 协调，怎样找到一个局部全纯坐标使度量成为标准欧氏度量？

</div>

<div data-mb-exercise="ch113-ex04">

**练习 113.4。** 对 (113.7) 的 Hermitian 矩阵，直接计算作用在秩一方向和其正交补上的特征值及行列式，由此重得 (113.8)。再说明将度量整体乘常数 $c>0$ 后，Ricci 形式与 Einstein 常数分别怎样变化。

</div>

<div data-mb-exercise="ch113-ex05">

**练习 113.5。** 若正复维数的闭复流形上存在两个 Kähler–Einstein 度量 $g_1,g_2$，分别满足 $\operatorname{Ric}_{g_i}=\lambda_i g_i$，由 (113.6) 推出 $\lambda_1[\omega_1]=\lambda_2[\omega_2]$（de Rham 类）。进一步证明，若 $\lambda_1>0$，则 $\lambda_2$ 不可能非正；提示是与 $\omega_2^{m-1}$ 楔积后积分。

</div>

[查看本章题解](SOLUTIONS.md#第一百一十三章)
