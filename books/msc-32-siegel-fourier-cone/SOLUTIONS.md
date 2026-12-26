# 习题解答

## 辛作用与 Fourier 指标

<div data-mb-solution="siegel-action-inversion-genus-one-answer" data-mb-for="siegel-action-inversion-genus-one">

**1.1** $A=D=0,B=-1,C=1$，所以 $M\cdot z=-1/z$ 且 $j(M,z)=z$。若 $z=x+iy$，则 $-1/z=(-x+iy)/(x^2+y^2)$，故虚部为 $y/(x^2+y^2)=y/|z|^2$。这与 $R=z$ 时的 $(R^*)^{-1}yR^{-1}$ 相同。

</div>

<div data-mb-solution="siegel-translation-symmetric-block-answer" data-mb-for="siegel-translation-symmetric-block">

**1.2** 直接按块相乘得到
$$
\begin{pmatrix}I&0\\B^T&I\end{pmatrix}
\begin{pmatrix}0&I\\-I&-B\end{pmatrix}
=\begin{pmatrix}0&I\\-I&B^T-B\end{pmatrix}.
$$
等于 $J$ 当且仅当 $B^T=B$。这时 $C=0,D=I$，所以作用为 $Z+B$，行列式因子为一。对称整数矩阵的独立条目可以分别任取整数，这使每个独立实部坐标的单位平移都成为周期。

</div>

<div data-mb-solution="siegel-fourier-half-integral-mode-answer" data-mb-for="siegel-fourier-half-integral-mode">

**1.3** 对称迹按对角位置用一次、非对角位置用两次，故唯一指标是
$$
T_0=\begin{pmatrix}2&3/2\\3/2&1\end{pmatrix}.
$$
$f(Z)$ 恰是 $e^{2\pi i\operatorname{tr}(T_0 Z)}$。取 Fourier 积分后，异频的周期积分都为零，同频的积分为一，所以 $a(T_0)=1$，且 $b_Y(T_0)=e^{-2\pi\operatorname{tr}(T_0Y)}$；对其他指标两套系数均为零。

</div>

<div data-mb-solution="siegel-central-parity-obstruction-answer" data-mb-for="siegel-central-parity-obstruction">

**1.4** 对 $M=-I_{2g}$，$A=D=-I_g$，$B=C=0$，故 $M\cdot Z=Z$，$j(M,Z)=(-1)^g$。变换律遂成为 $f(Z)=(-1)^{gk} f(Z)$；若 $gk$ 奇，所得等式强迫每点函数值为零。

</div>

<div data-mb-solution="siegel-fourier-integral-decay-derivative-answer" data-mb-for="siegel-fourier-integral-decay-derivative">

**1.5** $T_{11}=1,T_{22}=4$，而 $2T_{12}=-2$，故 $T_{12}=T_{21}=-1$。由对每个独立坐标的 Cauchy–Riemann 和分部积分，$\partial_{y_\ell}b_Y(T)=-2\pi m_\ell(T)b_Y(T)$。三项的因子依次是 $-2\pi,+4\pi,-8\pi$。$y_{12}$ 变化时，矩阵中 $Y_{12}$ 和 $Y_{21}$ 一起变化；迹中的这两项相等，因此中间系数按 $2T_{12}$ 取数。

</div>

## 正半定支撑与尖点方向

<div data-mb-solution="siegel-koecher-diagonal-shear-answer" data-mb-for="siegel-koecher-diagonal-shear">

**2.1** $U_m=\begin{pmatrix}1&m\\0&1\end{pmatrix}$，所以
$$
U_m^TTU_m=\begin{pmatrix}-1&-m\\-m&2-m^2\end{pmatrix},
\qquad \operatorname{tr}(U_m^TTU_m)=1-m^2.
$$
所有这些指标的原系数都与 $a(T)$ 相等。若 $a(T)\ne0$，在固定虚部为单位矩阵的环面上，频率系数的模为 $|a(T)|e^{2\pi(m^2-1)}$ 无界，违反 Fourier 积分的统一上界。故 $a(T)=0$。

</div>

<div data-mb-solution="siegel-koecher-offdiagonal-negative-direction-answer" data-mb-for="siegel-koecher-offdiagonal-negative-direction">

**2.2** 取 $v=(1,-1)^T$、$w=(1,1)^T$，则 $w^Tv=0$，且 $Tv=-v/2$，故 $v^TTv=-1$、$w^TTv=0$。这里 $U_m=I_2+m v w^T\in\mathrm{SL}_2(\mathbb Z)$，可用作命题 2.1 的合同变换。代入迹公式，$\operatorname{tr}T=2$，$\|w\|^2=2$，所以新迹为 $2-2m^2$。负方向来自两个坐标的组合，不由对角项单独决定。

</div>

<div data-mb-solution="siegel-koecher-semidefinite-zero-diagonal-answer" data-mb-for="siegel-koecher-semidefinite-zero-diagonal">

**2.3** 限制到第 $i,j$ 两个坐标，二次型 $T_{ii}s^2+2T_{ij}st+T_{jj}t^2$ 必非负。若 $T_{ii}>0$，对 $s$ 完成平方，得 $T_{jj}-T_{ij}^2/T_{ii}\ge0$；若 $T_{ii}=0$，固定 $t=1$，此式为 $s$ 的仿射函数，非负迫使 $T_{ij}=0$。由此总有 $|T_{ij}|^2\le T_{ii}T_{jj}$。第二种情形说明零对角项的行与列全零，这一点事实上不需要半整数条件。迹是各非负对角项之和，若为零则各项都为零，因而全矩阵为零。

</div>

<div data-mb-solution="siegel-koecher-derivative-uniform-cusp-answer" data-mb-for="siegel-koecher-derivative-uniform-cusp">

**2.4** 若 $m_\ell(T)$ 为第 $\ell$ 个独立频率，逐项微分产生因子 $2\pi i m_\ell(T)$。在 $Y=I_g$ 点，定理 1.2 的证明给 $|b_{I_g}(T)|\le C e^{-2\pi\delta\sum_j |m_j(T)|}$。因此
$$
C_\ell=\sum_{T\succeq0,\,T\ne0}2\pi |m_\ell(T)|\,|a(T)|e^{-2\pi\operatorname{tr}T}<\infty.
$$
对 $Y\succeq RI_g$ 且 $R\ge1$，每个求导项的绝对值至多为这一定义中的对应项乘 $e^{-2\pi(R-1)}$。由一致求和，即可与相应的原级数一起逐项微分；具体地，可沿单个实部坐标的线段积分导数级数，再利用同端的原级数收敛。$a(0)$ 微分为零，故所得导数至多为 $C_\ell e^{-2\pi(R-1)}$。

</div>

<div data-mb-solution="siegel-koecher-genus-one-missing-shear-answer" data-mb-for="siegel-koecher-genus-one-missing-shear">

**2.5** $f(z)=e^{-2\pi iz}$ 整函数且 $f(z+1)=f(z)$，$\mathrm{SL}_1(\mathbb Z)$ 只有单位元，所以自动满足其不变性。它只有频率 $-1$，在虚部趋于无穷时模长发散。它不满足全辛群的权 $k$ 变换律：用 $z=iy$ 和反演 $z\mapsto-1/z$，当 $y\to\infty$，左侧模长 $e^{2\pi/y}$ 趋于一，若变换律成立，右侧模长将是 $y^k e^{2\pi y}$，对任何固定整数 $k$ 都发散。这个反例只说明本章使用的两个对称条件在 $g=1$ 时太弱。

</div>
