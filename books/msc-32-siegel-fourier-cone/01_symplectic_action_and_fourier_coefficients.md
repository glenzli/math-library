# 第一章　辛群怎样变换上半空间，周期怎样标记频率

在一个复变量中，上半平面的点写作 $x+iy$，条件只是 $y>0$。要推广到一张对称矩阵，不能挨个检查虚部条目是否为正；对角线全正的矩阵也可能有一个方向的二次型为负。真正合适的约束是虚部正定。这个约束可以直接读成二维块向量的辛配对，于是一次分式变换是否仍落在上半空间，不必对每项分母另做估计。

## 把对称矩阵写成一个图空间

令 $\mathfrak H_g$ 为所有复对称 $g$ 阶矩阵 $Z=X+iY$，其中 $X,Y$ 实对称且 $Y$ 正定，$g\ge1$。独立复坐标是上三角的 $z_{ij}$（$i\le j$）。以 $M^T$ 表示转置、$M^*$ 表示共轭转置。取
$$
J=\begin{pmatrix}0&I_g\\-I_g&0\end{pmatrix},\qquad
M=\begin{pmatrix}A&B\\C&D\end{pmatrix}\in\mathrm{Sp}_{2g}(\mathbb R),
\quad M^TJM=J .
$$
所有矩阵块都是 $g$ 阶。把 $Z$ 视为图空间 $L_Z=\{(Zv,v):v\in\mathbb C^g\}$。

**命题 1.1（辛分式变换及虚部公式）。** 对 $Z\in\mathfrak H_g$，矩阵 $R=CZ+D$ 可逆，且
$$
M\cdot Z=(AZ+B)R^{-1}\in\mathfrak H_g,\qquad
\operatorname{Im}(M\cdot Z)=(R^*)^{-1}Y R^{-1}.
$$
这些变换给出一个全纯作用，并且 $j(M,Z)=\det(CZ+D)$ 满足
$$
j(M_1M_2,Z)=j(M_1,M_2\cdot Z)j(M_2,Z).
$$

**证明。** 对非零 $v$，令 $p=(Zv,v)$，则 $p^*Jp=-2i\,v^*Yv\ne0$。实辛矩阵保持这个配对。如果 $Rv=0$，那么 $Mp=((AZ+B)v,0)$ 的同一配对为零，矛盾，故 $R$ 可逆。设 $W=(AZ+B)R^{-1}$，于是 $M L_Z=L_W$。由于 $Z$ 对称，$L_Z$ 上的复双线性辛配对 $p^TJq$ 恒为零。辛变换保持它，所以 $L_W$ 上也恒为零。这对图空间等价于 $W^T=W$，因为对任意 $v',u'$ 的配对是 $(v')^T(W^T-W)u'$。再用共轭线性配对，有
$$
-2i\,(Rv)^*\operatorname{Im}(W)(Rv)=-2i\,v^*Yv.
$$
两边除去 $-2i$，对每个 $v$ 成立的 Hermitian 二次型相等给 $R^*\operatorname{Im}(W)R=Y$。这得到虚部公式与正定性。作用律来自对图空间先后作用，且逆矩阵在可逆域内的条目是全纯函数，故作用全纯。将 $M_2$ 再接 $M_1$，图空间参数依次乘 $C_2Z+D_2$ 和 $C_1(M_2\cdot Z)+D_1$；从另一边直接乘 $M_1M_2$ 得到同一个参数矩阵。取行列式便得所列乘积律。$\square$

对整辛子群 $\mathrm{Sp}_{2g}(\mathbb Z)$，权 $k\in\mathbb Z$ 的标量全纯变换律是
$$
f(M\cdot Z)=j(M,Z)^k f(Z).
$$
这里暂不在边界处附加生长条件。若 $B=B^T$ 为整数矩阵，取 $M=\begin{pmatrix}I&B\\0&I\end{pmatrix}$，它给 $Z\mapsto Z+B$，且 $j=1$。再取 $U\in\mathrm{SL}_g(\mathbb Z)$ 与 $M=\mathrm{diag}(U,(U^{-1})^T)$，它给 $Z\mapsto UZU^T$，仍有 $j=1$。下文只需这两种变换。

## 周期格的对偶频率

先只设 $f$ 对 $Z\mapsto Z+B$ 周期，$B$ 取遍整数对称矩阵。固定 $Y>0$，函数 $X\mapsto f(X+iY)$ 在 $\mathbb R^{g(g+1)/2}$ 的各独立坐标中具有单位周期。其频率可用对称矩阵 $T$ 表示；因为
$$
\operatorname{tr}(TX)=\sum_i T_{ii}x_{ii}+\sum_{i<j}2T_{ij}x_{ij},
$$
故 $T_{ii}\in\mathbb Z$、$2T_{ij}\in\mathbb Z$ 对 $i<j$，称为半整数指标。记与 $T$ 相应的上三角整频率向量为 $m(T)$。用 $dX$ 表示单位立方体 $\mathcal B=[0,1]^{g(g+1)/2}$ 上各独立坐标的 Lebesgue 测度，令
$$
b_Y(T)=\int_{\mathcal B} f(X+iY)e^{-2\pi i\operatorname{tr}(TX)}\,dX .
$$

**定理 1.2（Fourier 系数与虚部）。** $a(T)=e^{2\pi\operatorname{tr}(TY)} b_Y(T)$ 与正定 $Y$ 无关。并且
$$
f(Z)=\sum_T a(T)e^{2\pi i\operatorname{tr}(TZ)}
$$
在 $\mathfrak H_g$ 的每个紧集上绝对一致收敛。

**证明。** 设 $x_\ell,y_\ell$ 分别是同一独立位置的实部与虚部，$m_\ell$ 是对应整频率。整体全纯性给 $\partial_{y_\ell} f=i\partial_{x_\ell} f$。在任何固定正定 $Y$ 的邻域内，闭立方体上可对 $y_\ell$ 局部微分；按 $x_\ell$ 分部积分，因周期边界和整数频率，边界项抵消，得 $\partial_{y_\ell} b_Y(T)=-2\pi m_\ell b_Y(T)$。乘以 $e^{2\pi\operatorname{tr}(TY)}$ 后，各独立偏导数都是零；正定锥凸，因而该量处处是同一个 $a(T)$。

现让 $Y$ 限制在正定锥的任一紧子集。存在 $\delta>0$，能在每个独立坐标上给 $Y$ 加任意不超过 $\delta$ 的扰动而仍保持正定；这来自最小特征值在所选紧集有正下界。对每个 $T$ 取扰动 $\Delta_\ell=-\delta\,\operatorname{sgn}(m_\ell(T))$，只会用到有限种 $\Delta$，所以所有 $f(X+i(Y+\Delta))$ 在 $X\in\mathcal B$ 上统一有界，设上界为 $C$。由上一结论，
$$
|b_Y(T)|= e^{2\pi\operatorname{tr}(T\Delta)}|b_{Y+\Delta}(T)|
\le C\exp\!\left(-2\pi\delta\sum_\ell|m_\ell(T)|\right).
$$
右侧在整频率上可求和，给出绝对一致收敛。连续周期函数由其 Fourier 系数决定：若所有系数为零，则积分配对对所有三角多项式都为零；由三角多项式在连续周期函数中的一致稠密性，也可拿该函数的共轭作配对，得到平方积分为零。因此级数的和与原函数一致。$\square$

## 习题

<div data-mb-exercise="siegel-action-inversion-genus-one">

**1.1** 在 $g=1$ 时，对 $M=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ 写出分式变换与因子 $j$。直接算出 $\operatorname{Im}(M\cdot z)$，与命题 1.1 核对。

</div>

<div data-mb-exercise="siegel-translation-symmetric-block">

**1.2** 对任意实矩阵 $B$，计算 $\begin{pmatrix}I&B\\0&I\end{pmatrix}^TJ\begin{pmatrix}I&B\\0&I\end{pmatrix}$，证明恰在 $B$ 对称时它给出辛变换。解释对称整数 $B$ 对 Fourier 周期的作用。

</div>

<div data-mb-exercise="siegel-fourier-half-integral-mode">

**1.3** 在 $g=2$ 取 $f(Z)=\exp(2\pi i(2z_{11}+3z_{12}+z_{22}))$。找出唯一非零的 $a(T)$ 及其系数，写出固定虚部上的 $b_Y(T)$。这里只要求周期，不要求其他模对称。

</div>

<div data-mb-exercise="siegel-central-parity-obstruction">

**1.4** 考察全整辛群的中央元素 $-I_{2g}$，证明若 $gk$ 为奇数，则满足权 $k$ 标量变换律的 $f$ 恒为零。

</div>

<div data-mb-exercise="siegel-fourier-integral-decay-derivative">

**1.5** 在 $g=2$ 的半整数指标中，找出使 $\operatorname{tr}(TX)=x_{11}-2x_{12}+4x_{22}$ 的 $T$。计算 $b_Y(T)$ 分别对 $y_{11},y_{12},y_{22}$ 求偏导所得的系数，并说明为何中间一项不是只按 $T_{12}$ 乘一次。

</div>
