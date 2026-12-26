# 习题解答

## 第一章

<div data-mb-solution="head-column-datum-answer" data-mb-for="head-column-datum">

**练习 1.1 解。** 由 $\rho g=9800\,\mathrm{Pa/m}$，向下移动 $3\,\mathrm m$ 后表压增加 $29\,400\,\mathrm{Pa}$，所以 $p(1\,\mathrm m)=49\,000\,\mathrm{Pa}$。原零点下，两点的水头为
$$
h(1\,\mathrm m)=1\,\mathrm m+5\,\mathrm m=6\,\mathrm m,\qquad
h(4\,\mathrm m)=4\,\mathrm m+2\,\mathrm m=6\,\mathrm m.
$$
零点提高后，两点新高程为 $-2\,\mathrm m$ 和 $1\,\mathrm m$。表压原值代入得两点新水头皆为 $3\,\mathrm m$，水头差仍为零。

</div>

<div data-mb-solution="head-flow-cross-section-answer" data-mb-for="head-flow-cross-section">

**练习 1.2 解。** 两端水头依次为 $8\,\mathrm m$、$5\,\mathrm m$。无源和恒定截面积使轴向通量为常数，恒定 $K$ 因而给出水头斜率 $-3/4$。由 Darcy 定律，
$$
q=1.5\times10^{-4}\,\mathrm{m/s},\qquad
Q=qA_0=1.5\times10^{-5}\,\mathrm{m^3/s},\qquad
v_\mathrm{pore}=\frac{Q}{0.2A_0}=7.5\times10^{-4}\,\mathrm{m/s}.
$$
三个量的正号均表示沿轴坐标增大方向，水头在此方向下降而高程在上升。

</div>

<div data-mb-solution="head-tensor-direction-answer" data-mb-for="head-tensor-direction">

**练习 1.3 解。** 对任意无量纲向量 $(a,b,c)\ne(0,0,0)$，去掉 $10^{-5}\,\mathrm{m/s}$ 这一正因子，所给矩阵的二次型为
$$
3a^2+2ab+2b^2+c^2=2a^2+(a+b)^2+b^2+c^2>0.
$$
任一向量取非零值时，右端至少有一个平方项为正。该矩阵对称，故 $\mathbf K$ 正定。再计算
$$
\mathbf q=(-2,1,0)\,10^{-5}\,\mathrm{m/s},\qquad
\mathbf q\cdot\nabla h=-3\times10^{-5}\,\mathrm{m/s}.
$$
对比 $-\nabla h=(-1,1,0)$，首坐标之比为 $2$，第二坐标之比为 $1$，所以两者不平行。负内积表明沿通量方向水头仍降低。

</div>

<div data-mb-solution="head-uniform-source-answer" data-mb-for="head-uniform-source">

**练习 1.4 解。** 局部守恒为 $q'(x)=s_0$。因 $q=-Kh'$ 而两端水头相等，有 $\int_0^Lq(x)\,\mathrm dx=0$。将 $q(x)=s_0x+C$ 代入积分可得 $C=-s_0L/2$。由 $h(0)=H$ 积分得
$$
q(x)=s_0(x-L/2),\qquad h(x)=H+\frac{s_0}{2K}x(L-x).
$$
此水头满足另一端的值 $H$，代回 Darcy 定律和局部守恒可得原式。左端外向法线指向负 $x$，其流出率为 $-A_0q(0)=A_0s_0L/2$。右端外向法线指向正 $x$，流出率为 $A_0q(L)=A_0s_0L/2$。两处合计 $A_0Ls_0$，正好等于整段柱内的补给。

</div>

<div data-mb-solution="head-net-balance-counterexample-answer" data-mb-for="head-net-balance-counterexample">

**练习 1.5 解。** 对剖面求导并代入 Darcy 定律，
$$
q(x)=\frac{2\pi Ka}{L}\sin(2\pi x/L),\qquad
s(x)=q'(x)=\frac{4\pi^2Ka}{L^2}\cos(2\pi x/L).
$$
两端 $q(0)=q(L)=0$，所以总净流出率为 $A_0[q(L)-q(0)]=0$。然而 $s$ 在 $x=L/2$ 为负，且在该点附近仍为负，故这个水头和通量不满足无源局部守恒。全柱收支只检查了 $s$ 的一个积分，该积分恰好把正负值抵消。

</div>

## 第二章

<div data-mb-solution="layers-reverse-order-answer" data-mb-for="layers-reverse-order">

**练习 2.1 解。** 两层的总水头降比例 $R_{\mathrm{tot}}=10^5(1+1/3)\,\mathrm s$ 与层序无关，故正向通量仍为 $7.5\times10^{-6}\,\mathrm{m/s}$。现在底层的 $R_i$ 是 $10^5/3\,\mathrm s$，从底面到界面的水头降是 $0.25\,\mathrm m$，因此界面水头为 $7.75\,\mathrm m$，原层序的界面水头为 $7.25\,\mathrm m$。水头的分段斜率随各介质的位置互换，总水头差、通量和等效 $K_\perp$ 均相同。

</div>

<div data-mb-solution="layers-infer-conductivity-answer" data-mb-for="layers-infer-conductivity">

**练习 2.2 解。** 当 $q=2\times10^{-6}\,\mathrm{m/s}$ 时，计算水头差与通量之比得 $R_{\mathrm{tot}}=1.5\times10^5\,\mathrm s$。底层贡献 $R_1=2\,\mathrm m/(2\times10^{-5}\,\mathrm{m/s})=10^5\,\mathrm s$，上层的 $R_2=5\times10^4\,\mathrm s$，于是
$$
K_2=\frac{1\,\mathrm m}{5\times10^4\,\mathrm s}=2\times10^{-5}\,\mathrm{m/s}.
$$
若 $q=4\times10^{-6}\,\mathrm{m/s}$，相同水头差所要求的总比例为 $7.5\times10^4\,\mathrm s$，比底层单独的 $R_1$ 还小。任意有限正 $K_2$ 会加上正的 $R_2$，所以第二个读数在给定模型中不可实现。

</div>

<div data-mb-solution="layers-mean-inequality-answer" data-mb-for="layers-mean-inequality">

**练习 2.3 解。** 对两组分量 $\sqrt{d_iK_i}$ 与 $\sqrt{d_i/K_i}$ 应用 Cauchy–Schwarz 不等式，
$$
B^2=\left(\sum_i d_i\right)^2
\le\left(\sum_i d_iK_i\right)\left(\sum_i d_i/K_i\right).
$$
两和均为正，整理即得 $K_\perp\le K_\parallel$。等号当且仅当两个正向量成比例。对应分量的比是 $K_i$，故充要条件是所有 $K_i$ 相等，这也包括单层情形。两层等厚时，
$$
K_\perp=\frac{2\varepsilon}{1+\varepsilon}K_2,\qquad
K_\parallel=\frac{1+\varepsilon}{2}K_2.
$$
令 $\varepsilon\to0^+$，调和平均趋于零，算术平均趋于 $K_2/2$。

</div>

<div data-mb-solution="layers-pure-neumann-compatibility-answer" data-mb-for="layers-pure-neumann-compatibility">

**练习 2.4 解。** 顶面外法向为正 $z$，底面外法向为负 $z$，所以两处给定的是同一个向上通量 $q_z=2\times10^{-6}\,\mathrm{m/s}$。以任意水头 $C$ 为底面值，令
$$
h(z)=C-q_z\int_0^z\frac{1}{K(\zeta)}\,\mathrm d\zeta,
\qquad K(\zeta)=K_i\quad(z_{i-1}<\zeta<z_i).
$$
它分层为仿射函数，界面处连续，且各层均有 $-K_i h'=q_z$。侧面通量为零，故它满足所有条件。定理 2.1 说明每个解都与此构造只差一个常数，因此给出了全体解。顶面水头减去底面水头为
$$
-q_z\left(10^5+\frac{10^5}{3}\right)\mathrm s=-\frac4{15}\,\mathrm m.
$$
若顶部的外向通量改为零，外边界总流出为 $-LW\,q_z$，而总源强为零，违反定理 2.1 所给的相容条件。

</div>

<div data-mb-solution="layers-head-energy-minimum-answer" data-mb-for="layers-head-energy-minimum">

**练习 2.5 解。** 写 $u=v-h$，则 $u(0)=u(B)=0$。按层展开，
$$
E(v)-E(h)=\sum_i\int_{z_{i-1}}^{z_i}K_i h'u'\,\mathrm dz
+\frac12\sum_i\int_{z_{i-1}}^{z_i}K_i|u'|^2\,\mathrm dz.
$$
对所有层都有 $K_i h'=-q_z$，故第一项为 $-q_z\sum_i[u(z_i)-u(z_{i-1})]=0$。这里 $u$ 的界面连续性使端点和消去。余下的平方积分非负，并且当且仅当 $u'$ 在每层恒为零时取零，由 $K_i>0$ 和 $u'$ 的层内连续性可知。此时 $u$ 在各层为常数，连续性与 $u(0)=0$ 使所有常数为零。因此 $v=h$ 是唯一的极小情形。

</div>

## 第三章

<div data-mb-solution="storage-layer-volume-answer" data-mb-for="storage-layer-volume">

**练习 3.1 解。** 由 $S=bS_s$ 得 $S=4\times10^{-4}$。按参考体积计，单位水平面积上的储量变化为 $S\Delta h$，所以总储量变化为
$$
\Delta V_{\mathrm{ref}}
=(25\,\mathrm{m^2})(4\times10^{-4})(-0.3\,\mathrm m)
=-3\times10^{-3}\,\mathrm{m^3}.
$$
在这一时间段上积分守恒式，内部没有补给，累计净流出量等于储量变化的相反数，即 $3\times10^{-3}\,\mathrm{m^3}$。

</div>

<div data-mb-solution="storage-neumann-cosine-answer" data-mb-for="storage-neumann-cosine">

**练习 3.2 解。** 记 $\lambda=\mathcal D\pi^2/L^2$。取
$$
h(x,t)=H+A\exp(-\lambda t)\cos(\pi x/L).
$$
其时间导数为 $-\lambda A\exp(-\lambda t)\cos(\pi x/L)$，而 $\mathcal D h_{xx}$ 是同一个表达式。初始值正确，且 $h_x=-A(\pi/L)\exp(-\lambda t)\sin(\pi x/L)$ 在两端为零，所以 $-Th_x$ 在两端也为零。横向导数恒为零，另外两边无通量。定理 3.1 给出唯一性。余弦在 $[0,L]$ 的积分为零，因为其原函数为 $(L/\pi)\sin(\pi x/L)$，所以条带的平均水头在每一时刻均为 $H$。

</div>

<div data-mb-solution="storage-two-mode-decay-answer" data-mb-for="storage-two-mode-decay">

**练习 3.3 解。** 置 $\lambda=\mathcal D\pi^2/L^2$。空间二阶导数分别使两个正弦项乘以 $-\pi^2/L^2$ 和 $-4\pi^2/L^2$。因此水头为
$$
h(x,t)=H+A\exp(-\lambda t)\sin(\pi x/L)
+A\exp(-4\lambda t)\sin(2\pi x/L).
$$
可逐项代入验证方程，两个正弦在两端都为零且初值相符，所以由定理 3.1 知这是唯一解。第一项减半发生在 $t_*=(\ln 2)/\lambda$，有 $\exp(-4\lambda t_*)=1/16$，第二项系数为 $A/16$。若比较超额水头，将当时剖面乘二得到的第二项系数只有 $A/8$，而初值的第二项系数为 $A$。即使连同基准水头 $H$ 一起比较，差中仍有非零的 $\sin(2\pi x/L)$ 项，故两个剖面在整个区间上也不成所问的倍数关系。

</div>

<div data-mb-solution="radial-annulus-flow-sign-answer" data-mb-for="radial-annulus-flow-sign">

**练习 3.4 解。** 因 $r/a=3$、$R/a=9$，有 $\ln(r/a)/\ln(R/a)=1/2$，从而 $h(6\,\mathrm m)=11.5\,\mathrm m$。内圆水头较高，代入径向流率式得
$$
Q=-\frac{2\pi(2\times10^{-5}\,\mathrm{m^2/s})(-1\,\mathrm m)}{\ln9}
=\frac{4\pi\times10^{-5}}{\ln9}\,\mathrm{m^3/s}>0.
$$
外圆的外法向指向大半径，环域从外圆流出 $Q$。内圆的外法向指向小半径，故按环域的外向规范计流出率为 $-Q$，水从此处进入环域。

</div>

<div data-mb-solution="storage-sealed-domain-mean-answer" data-mb-for="storage-sealed-domain-mean">

**练习 3.5 解。** 积分方程 $S h_t+\nabla_{xy}\cdot\mathbf J=f_0$，并用散度定理与零外通量条件。若 $\langle h\rangle=|D|^{-1}\int_Dh\,\mathrm dA$，得到
$$
S|D|\frac{\mathrm d\langle h\rangle}{\mathrm dt}=f_0|D|,
\qquad
\frac{\mathrm d\langle h\rangle}{\mathrm dt}=\frac{f_0}{S}.
$$
给定常数初值时，$h(x,y,t)=H+(f_0/S)t$ 的空间梯度为零，时间项正好等于源强，且初始水头正确。定理 3.1 给出唯一性。在这一理想线性模型中，若存在稳态，同样的积分关系将要求 $0=f_0|D|$，与 $f_0>0$、$|D|>0$ 矛盾。

</div>
