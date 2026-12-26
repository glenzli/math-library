# 习题解答

## 第一章

<div data-mb-solution="pv01-moving-origin-solution" data-mb-for="pv01-moving-origin">

**1.1　移动原点和坐标方向。** 记逆时针旋转为 $Q_\alpha$。对 $z=Q_\alpha x+p$，有 $\langle z,n(\theta)\rangle=\langle x,Q_{-\alpha}n(\theta)\rangle+\langle p,n(\theta)\rangle$。在 $x\in K$ 上取最大值得到

$$
h_*(\theta)=h(\theta-\alpha)+\langle p,n(\theta)\rangle.
$$

$\langle p,n(\theta)\rangle$ 的二阶导数等于本身的相反数。由 $\rho_*=h_*+h_*''$ 得 $\rho_*(\theta)=\rho(\theta-\alpha)$。题中的圆满足 $h_*=2+3\cos\theta$、$\rho_*=2$，所以在 $\theta=\pi$ 的支撑值为 $-1$。

</div>

<div data-mb-solution="pv01-ellipse-support-radius-solution" data-mb-for="pv01-ellipse-support-radius">

**1.2　椭圆的支撑函数。** 椭圆盘是单位圆盘在矩阵 $\operatorname{diag}(a,b)$ 下的像。沿 $n(\theta)$ 的最大投影等于 $q(\theta)=(a\cos\theta,b\sin\theta)$ 在单位盘上的最大内积，故由 Cauchy–Schwarz 不等式，$h=|q|=\sqrt{a^2\cos^2\theta+b^2\sin^2\theta}$。$q$ 从不为零，所以可两次求导。利用 $q''=-q$ 得到

$$
h'=\frac{q\cdot q'}{h},\qquad
h+h''=\frac{|q'|^2}{h}-\frac{(q\cdot q')^2}{h^3}
=\frac{\det(q,q')^2}{h^3}=\frac{a^2b^2}{h^3}.
$$

倒数的几何意义也可直接核对。沿给定法向的唯一支撑点是 $(a^2\cos\theta,b^2\sin\theta)/h$。该点的法向投影等于 $h$，切向投影等于 $h'$，所以其速度为 $(h+h'')t$，且速度系数严格为正。角度变化率相对于弧长为 $1/(h+h'')$，故上式确为曲率半径。

</div>

<div data-mb-solution="pv01-axis-radius-balance-solution" data-mb-for="pv01-axis-radius-balance">

**1.3　半径记录有多少自由度。** 在 $0$ 到 $2\pi$ 上将半径与 $\cos\theta$、$\sin\theta$ 配对。不同整数频率的正弦或余弦乘积积分为零，同频正弦与余弦也正交。这些关系由积化和差公式得到。$\cos^2\theta$ 和 $\sin^2\theta$ 的积分都为 $\pi$，所以两个配对分别是 $\pi B$ 和 $\pi C$。命题 1.3 迫使 $B=C=0$。余下的 $A+D\cos(2\theta)$ 的最小值为 $A-|D|$，正曲率要求 $A>|D|$。周长 $L=\int_0^{2\pi}\rho\,d\theta=2\pi A$，因为 $ds=\rho\,d\theta$。

</div>

<div data-mb-solution="pv01-parallel-curve-solution" data-mb-for="pv01-parallel-curve">

**1.4　向外移一段相同距离。** 对 $p\in K$、$|q|\le r$，有 $\langle p+q,n\rangle\le h+r$，用 $p=x(\theta)$、$q=rn(\theta)$ 即达到等号，故 $h_{K_r}=h+r$。这个达到等号的点 $x_r(\theta)$ 位于支撑线上，所以在边界上。又因 $x_r'=(\rho+r)t$，它处处正则。若 $x_r(\theta)=x_r(\phi)$，用法向 $n(\theta)$ 取该点的投影，得到

$$
h(\theta)+r=\langle x(\phi),n(\theta)\rangle+r\langle n(\phi),n(\theta)\rangle\le h(\theta)+r.
$$

两个上界必须同时达到。由于 $r>0$，后一项在 $n(\phi)=n(\theta)$ 时才达上界，所以 $\theta,\phi$ 是同一个圆周参数。正则单射加上参数圆周的紧性，给出嵌入。

事实上 $x_r$ 走过整条 $\partial K_r$。任取边界点 $y$，用紧性取一个离它最近的 $p\in K$。若 $|y-p|<r$，$y$ 就在包含于 $K_r$ 的开球中，与边界点矛盾。因此 $|y-p|=r$。令 $n=(y-p)/r$。对任意 $z\in K$，沿从 $p$ 到 $z$ 的线段计算到 $y$ 的平方距离。最近性使该函数在起点的右导数非负，即 $-2\langle y-p,z-p\rangle\ge0$。这表明 $p$ 最大化沿 $n$ 的投影，于是 $p=x(\theta)$、$y=x_r(\theta)$。

$x_r'$ 沿 $t$ 且速度为 $\rho+r$，因此曲率半径是 $\rho+r$，周长是 $\int_0^{2\pi}(\rho+r)\,d\theta=L+2\pi r$。

</div>

<div data-mb-solution="pv01-constant-width-solution" data-mb-for="pv01-constant-width">

**1.5　定宽曲线的周长。** 沿 $n(\theta)$ 的最大投影是 $h(\theta)$，最小投影为 $-h(\theta+\pi)$，因为 $n(\theta+\pi)=-n(\theta)$。两条平行支撑线的距离是两投影刻度的差，即 $h(\theta)+h(\theta+\pi)$。由 $\rho=h+h''$ 和周期性，$L=\int_0^{2\pi}\rho\,d\theta=\int_0^{2\pi}h\,d\theta$。若宽度等于 $w$，在一整圈上积分宽度等式。两个支撑值的积分都等于 $L$，因此 $2\pi w=2L$，即 $L=\pi w$。

</div>

## 第二章

<div data-mb-solution="pv02-ellipse-nondegenerate-solution" data-mb-for="pv02-ellipse-nondegenerate">

**2.1　椭圆的顶点会不会退化。** 记 $v=(a^2\sin^2u+b^2\cos^2u)^{1/2}$。因为 $\partial_s=v^{-1}\partial_u$，所以 $\kappa_{ss}=v^{-2}\kappa_{uu}-v_u v^{-3}\kappa_u$，在顶点只剩第一项。正文的 $\kappa_u$ 可写成 $-3ab(a^2-b^2)(\sin u\cos u)v^{-5}$。在顶点对 $u$ 求导时，来自 $v^{-5}$ 的乘积项也消失，于是

$$
\kappa_{ss}=-\frac{3ab(a^2-b^2)\cos(2u)}{v^7}\quad\text{在四个顶点成立。}
$$

长轴端点 $v=b$、$\cos(2u)=1$，所以二阶导数为 $-3a(a^2-b^2)/b^6<0$。短轴端点 $v=a$、$\cos(2u)=-1$，为 $3b(a^2-b^2)/a^6>0$。故这四个极值都非退化。当 $a=b$ 时曲率恒定，导数与二阶导数在每个点都为零，也就没有孤立的顶点。

</div>

<div data-mb-solution="pv02-finite-extrema-alternate-solution" data-mb-for="pv02-finite-extrema-alternate">

**2.2　有限顶点时的极值次序。** 各相邻顶点之间，连续函数 $d\kappa/ds$ 从不为零，所以在整段开弧上取固定符号。跨越一个顶点时，符号从正到负给严格局部最大，从负到正给严格局部最小。若两侧同号，曲率在该点附近保持单调，因而这个顶点不是局部极值。

略过两侧同号的顶点后，每次经过剩余顶点都改变曲率导数的符号。改变方向必然正负交替，所以最大与最小在整个参数圆周上交替且数目相等。由 $d\kappa/ds=-\rho'/\rho^3$，变号点与 $\rho'$ 的变号点相同。引理 2.1 给出至少四次，故两类极值各至少有两个。

</div>

<div data-mb-solution="pv02-central-symmetry-solution" data-mb-for="pv02-central-symmetry">

**2.3　成对出现的顶点。** 如果 $x(\theta)$ 在 $K$ 上取得沿 $n(\theta)$ 的最大投影，由 $K=2p-K$，变换 $x\mapsto2p-x$ 就把最大点变成沿 $-n(\theta)$ 的最大点。最大点的唯一性给出 $x(\theta+\pi)=2p-x(\theta)$。求导得 $x'(\theta+\pi)=-x'(\theta)$，再比较 $x'=\rho t$ 及 $t(\theta+\pi)=-t(\theta)$，得到 $\rho(\theta+\pi)=\rho(\theta)$，所以曲率也相等。

非圆情形中，$\rho$ 非常数，因为恒定的 $\rho$ 会使 $x-\rho n$ 恒定。将 $\rho$ 看成周期为 $\pi$ 的函数，它在这个参数圆周上取得最大和最小，二者的值不同，故出现在不同的参数点，且两处导数为零。把两个点各平移 $\pi$ 还得到两个不同的点。于是以 $2\pi$ 为周期的原曲线拥有至少四个顶点。

</div>

<div data-mb-solution="pv02-harmonic-construction-solution" data-mb-for="pv02-harmonic-construction">

**2.4　造出有 $2m$ 个顶点的曲线。** 求导得 $x'=\rho t$，其中 $\rho=R-(m^2-1)a\cos(m\theta)>0$。固定 $\beta$，有

$$
\partial_\theta\langle x(\theta),n(\beta)\rangle=\rho(\theta)\sin(\beta-\theta).
$$

投影在 $(\beta,\beta+\pi)$ 上严格递减，在 $(\beta+\pi,\beta+2\pi)$ 上严格递增。周期性意味着其唯一最大点为 $\theta=\beta$ 模 $2\pi$，最大值为 $h(\beta)$。这也证明 $x$ 单射，因为 $x(\theta)=x(\beta)$ 会使 $x(\theta)$ 达到同一个最大投影。

令 $K=\bigcap_\beta\{p:\langle p,n(\beta)\rangle\le h(\beta)\}$。它闭而凸，且由条件 $h\ge R-|a|>0$ 包含一个原点附近的圆盘。每个 $p\ne0$ 取方向 $n=p/|p|$ 即得 $|p|\le\max h$，故 $K$ 有界。上面的投影计算表明所有 $x(\theta)$ 均属于 $K$ 且取得至少一个等号，故在边界上。反过来，若 $p\in\partial K$，某个方向的约束必为等号。否则紧的方向圆周上 $h(\beta)-\langle p,n(\beta)\rangle$ 有正下界，$p$ 周围的小球就包含在 $K$ 中。若等号发生在 $\beta$，对这个非负函数在最小点求导得 $\langle p,t(\beta)\rangle=h'(\beta)$，原等号给 $\langle p,n(\beta)\rangle=h(\beta)$，所以 $p=x(\beta)$。

每个方向的支撑直线只包含一个边界点。若边界含非退化线段，取线段内任一点的支撑方向，则两端点也应达到同一最大投影，矛盾。因此 $K$ 严格凸。$x'=\rho t$ 的速度处处正，弧长曲率为 $1/\rho$。由 $\rho'=m(m^2-1)a\sin(m\theta)$，共有 $2m$ 个不同零点，也就是 $2m$ 个顶点。

</div>

<div data-mb-solution="pv02-double-turn-crossing-solution" data-mb-for="pv02-double-turn-crossing">

**2.5　绕两圈的曲线在哪儿自交。** 将积化和差公式代入对切向位移的积分，得到

$$
\begin{aligned}
x_1(\theta)&=\cos\theta-1+\varepsilon\bigl(\tfrac13(\cos(3\theta/2)-1)+\cos(\theta/2)-1\bigr),\\
x_2(\theta)&=\sin\theta+\varepsilon\bigl(\tfrac13\sin(3\theta/2)+\sin(\theta/2)\bigr).
\end{aligned}
$$

所以 $x(0)=(0,0)$，$x(2\pi)=(-8\varepsilon/3,0)$，两个参数顶点的像不同。余弦项在 $\theta\mapsto4\pi-\theta$ 下保持不变，正弦项变号。因此 $x_1(4\pi-\theta)=x_1(\theta)$，$x_2(4\pi-\theta)=-x_2(\theta)$。又有 $x_2(\pi)=2\varepsilon/3>0$，而 $x_2(3\pi/2)=-1+(2\sqrt2/3)\varepsilon<0$。由介值定理，存在 $\theta\in(\pi,3\pi/2)$ 使 $x_2(\theta)=0$，于是 $x(4\pi-\theta)=x(\theta)$。

两个参数不同，其单位切向量分别为 $(-\sin\theta,\cos\theta)$ 和 $(\sin\theta,\cos\theta)$。行列式为 $-2\sin\theta\cos\theta\ne0$，因为开区间 $(\pi,3\pi/2)$ 内两者均非零。所以这个自交是横截的。这说明正曲率和闭合条件若仅施加在浸入曲线上，仍可以只得到两个顶点。

</div>
