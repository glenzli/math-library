# 第一章　用弧长和曲率测量周长的变化

沿椭圆走一圈时，靠近长轴端点的一小段转向得更急。改变走路的速度，也会改变单位时间内转过的角度。若比较椭圆上两段等长的小弧，切线转过的角度就能区分它们的弯曲程度。于是可以把这个角度变化除以实际走过的距离，再把弧段缩到一点。等到我们允许整条曲线变形，就可以用所得的点态量算出哪些位移会缩短周长。

## 1.1 用走过的距离作参数

取带有标准欧氏内积和标准定向的平面 $\mathbb R^2$。记 $J(x,y)=(-y,x)$ 为逆时针旋转 $\pi/2$ 的线性映射，记 $\det(X,Y)$ 为以向量 $X,Y\in\mathbb R^2$ 作两列的行列式。令 $S^1=\mathbb R/(2\pi\mathbb Z)$，赋予参数 $u$ 增大的方向。光滑正则闭曲线是光滑映射 $\gamma\colon S^1\to\mathbb R^2$，满足 $\gamma_u(u)\ne 0$ 对每个 $u$ 成立。它是嵌入曲线当且仅当它还单射。确实，单射的 $\gamma$ 会把参数圆周的闭集映成紧集，因而在其像内仍是闭集，所以从像回到参数的逆映射连续。

令 $v(u)=|\gamma_u(u)|$。弧长元、单圈周长和弧长导数分别为

$$
ds=v(u)\,du,\qquad L=\int_0^{2\pi}v(u)\,du,\qquad
\partial_s=v(u)^{-1}\partial_u.
$$

由于 $v$ 光滑且始终为正，把它周期延拓后，$s(u)=\int_0^u v(w)\,dw$ 严格递增。关系 $s(u+2\pi)=s(u)+L$ 使 $s$ 成为到 $\mathbb R/(L\mathbb Z)$ 的光滑可逆参数。在自交点，弧长和切线仍按各自的原像分别定义。若 $v$ 消失，弧长导数的表达式在相应参数处失效。

**定义 1.1（有向曲率）**。令 $T=\partial_s\gamma$ 为单位切向量，令 $N=JT$ 为左单位法向量。由于 $T\cdot T=1$，其弧长导数 $\partial_s T$ 与 $T$ 正交。有向曲率 $\kappa\colon S^1\to\mathbb R$ 是由 $\partial_s T=\kappa N$ 确定的光滑函数。再对 $N=JT$ 求导得到 $\partial_sN=-\kappa T$。即使 $\kappa=0$，$N$ 仍由切向量定义。

从参数导数也能读出曲率。把 $\gamma_u=vT$ 再对 $u$ 求导，得到 $\gamma_{uu}=v_u T+v^2\kappa N$，因此

$$
\kappa=\frac{\det(\gamma_u,\gamma_{uu})}{|\gamma_u|^3}.
$$

受参数速度影响的项 $v_u T$ 在行列式中消失。改变遍历方向时，$T$ 和 $N$ 同时变号，有向曲率也变号，曲率向量 $\kappa N$ 在对应参数处保持一致。

## 1.2 椭圆的轴端与嵌入曲线的反弯

取 $a>b>0$，设 $\gamma(u)=(a\cos u,b\sin u)$。速度平方是 $a^2\sin^2u+b^2\cos^2u$，而

$$
\det\bigl((-a\sin u,b\cos u),(-a\cos u,-b\sin u)\bigr)=ab.
$$

所以 $\kappa(u)=ab/(a^2\sin^2u+b^2\cos^2u)^{3/2}$。长轴右端 $u=0$ 的曲率为 $a/b^2$，短轴上端 $u=\pi/2$ 的曲率为 $b/a^2$，两者的比值是 $(a/b)^3$。半径为 $R$ 的圆对应 $a=b=R$，这时每一点的曲率都是 $1/R$。在椭圆端点，以曲率相同的圆来衡量局部弯曲，会得到两个不同的半径 $b^2/a$ 和 $a^2/b$。

椭圆的曲率处处同号，嵌入性本身只约束不同参数点能否碰在一起。考虑极坐标曲线 $\gamma(u)=r(u)e(u)$，其中 $e(u)=(\cos u,\sin u)$，$r(u)=1+\tfrac13\cos(2u)>0$。不同的极角对应不同的射线，因而映射单射。由 $e_u=Je$ 和 $\gamma_u=r_ue+rJe$，其速度为 $\sqrt{r_u^2+r^2}>0$。再求一次导数得到 $\gamma_{uu}=(r_{uu}-r)e+2r_uJe$，于是曲率的分子是

$$
r^2+2r_u^2-r r_{uu}.
$$

在 $u=0$ 处分子为 $(4/3)(8/3)>0$，在 $u=\pi/2$ 处为 $(2/3)(-2/3)<0$。这条光滑嵌入闭曲线在两段弧上朝相反方向弯曲，因此变形时需要保留曲率的符号。

## 1.3 位移的法向分量怎样改变周长

让曲线在时刻 $t$ 变成 $\Gamma(\cdot,t)$，其中 $\Gamma\colon S^1\times I\to\mathbb R^2$ 光滑，$I\subset\mathbb R$ 是开区间，每一时刻的截面都是正则闭曲线。$v,T,N,\kappa,\partial_s,ds$ 现在都按当时的截面定义。将固定参数 $u$ 的速度分解为 $\Gamma_t=\alpha T+\beta N$，其中 $\alpha,\beta\colon S^1\times I\to\mathbb R$。例如，在固定的圆上改用 $u+t$ 作参数，速度全部沿切线，行进轨迹仍是一开始的圆。周长公式中的切向贡献应当在把整圈加起来时抵消。

**命题 1.2（周长的一阶变分）**。在上述条件下，逐点有 $v_t/v=\partial_s\alpha-\kappa\beta$。对每个 $t\in I$，周长 $L(t)$ 满足

$$
L'(t)=-\int_{\Gamma(\cdot,t)}\kappa\beta\,ds.
$$

这里的积分沿参数圆周进行，曲线的像有重叠时，每次经过都计入积分。

**证明。** 正则性允许对范数求导，混合偏导可交换，故

$$
v_t=T\cdot\partial_u\Gamma_t
    =vT\cdot\partial_s(\alpha T+\beta N)
    =v(\partial_s\alpha-\kappa\beta).
$$

最后一个等号用到了 $\partial_sT=\kappa N$ 和 $\partial_sN=-\kappa T$。在固定紧参数区间 $[0,2\pi]$ 上对光滑被积函数求时间导数，得到 $L'(t)=\int(\partial_s\alpha-\kappa\beta)\,ds$。其中 $\int\partial_s\alpha\,ds=\int_0^{2\pi}\partial_u\alpha\,du=0$，因为 $\alpha$ 周期闭合。于是只剩法向项。

对一个固定的 $\gamma$，任意光滑法向速度 $\beta(u)$ 都可通过 $\Gamma(u,t)=\gamma(u)+t\beta(u)N(u)$ 在 $t=0$ 实现。事实上 $\gamma_u$ 的范数在参数圆周上有正下界，$\partial_u(\beta N)$ 有有限上界，因而在充分小的 $|t|$ 下 $\Gamma_u$ 仍不为零。这把变分式变成关于任意光滑函数 $\beta$ 的线性泛函。用弧长内积 $\langle f,g\rangle=\int fg\,ds$ 表示它，梯度就是 $-\kappa$。唯一性来自把两个候选梯度之差作为测试函数，得到差的平方积分为零，再由连续性得到处处相等。

若令法向速度为 $\kappa$，周长瞬时变化率便是 $-\int\kappa^2\,ds$。对正则闭曲线这个值严格小于零。否则 $\kappa$ 处处为零，单位切向量 $T$ 在整个弧长圆周上恒定，一圈的位移就等于长度为 $L>0$ 的向量 $LT$，与闭合条件矛盾。这个速度选择给出了[第二章](02_curve_shortening_and_graphs.md)的几何演化方程。

## 1.4 练习

<div data-mb-exercise="ch01-reparametrization">

**1.1　重排时钟。** 设 $\phi\colon S^1\to S^1$ 是光滑微分同胚，$\widetilde\gamma=\gamma\circ\phi$。用任意局部提升的导数计算 $\widetilde v,\widetilde T,\widetilde N,\widetilde\kappa$，说明曲率向量和周长怎样变换。对 $\gamma(u)=R(\cos u,\sin u)$ 和 $\phi(u)=-u-\tfrac12\sin u\pmod{2\pi}$ 写出 $\widetilde v$ 与 $\widetilde\kappa$。

</div>

<div data-mb-exercise="ch01-zero-mean-stationarity">

**1.2　限制平均法向速度。** 证明一个光滑正则闭曲线在每个满足 $\int\beta\,ds=0$ 的光滑法向速度下都有零周长一阶变分，当且仅当它有常有向曲率。证明此时曲线的像是一个圆，并说明何时能排除多次遍历。

</div>

<div data-mb-exercise="ch01-open-endpoint-terms">

**1.3　没有闭合的弧。** 将周长变分改写为区间 $[0,1]$ 上光滑正则弧的长度变分，写出端点项。应用到 $\Gamma(u,t)=((1+t)u,0)$，其中 $|t|<1/2$，并用直接计算核对长度变化率。

</div>

<div data-mb-exercise="ch01-ellipse-stretch">

**1.4　沿长轴拉伸椭圆。** 对 $a>b>0$ 和 $|t|$ 充分小，令 $\Gamma(u,t)=((a+t)\cos u,b\sin u)$。分别从速度积分和法向变分计算 $L'(0)$，得到两个表面不同的积分。找出它们的被积函数之差是哪个周期函数的导数。

</div>

<div data-mb-exercise="ch01-polar-inflections">

**1.5　第一次反弯在哪里出现。** 将极坐标曲线的半径改为 $r(u)=1+\varepsilon\cos(2u)$，其中 $0\le\varepsilon<1$。找出曲率首次出现零点的 $\varepsilon$ 及对应参数点，并判定哪些 $\varepsilon$ 给出既有正曲率又有负曲率的嵌入闭曲线。

</div>
