# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 记 $k=\mu/d^3$。将 $n=(e_1+e_2)/\sqrt2$ 代入命题 1.4，得
$$
T_p=k
\begin{pmatrix}
1/2&3/2&0\\
3/2&1/2&0\\
0&0&-1
\end{pmatrix}.
$$
因此 $\ddot x(0)=T_p(he_1)=\tfrac{kh}{2}e_1+\tfrac{3kh}{2}e_2$。它有非零的 $e_2$ 分量，所以不沿初始位移。初始相对速度为零，按命题 1.5 的长度求导公式，
$$
L''(0)=\frac{(he_1)\cdot T_p(he_1)}{h}=\frac{kh}{2}>0.
$$
由命题 1.5，距离起初增大。决定这个起始变化的是加速度沿位移方向的投影，而非整个加速度向量。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 由 $|dn+hv|^2=d^2+h^2$ 以及定义 1.1，
$$
A_p(hv)
=\mu d\left(\frac1{d^3}-\frac1{(d^2+h^2)^{3/2}}\right)n
-\frac{\mu h}{(d^2+h^2)^{3/2}}v.
$$
命题 1.4 给出 $T_p(hv)=-\mu h v/d^3$。一阶项没有径向分量，而精确差值的径向分量为正，因为 $h>0$ 使 $(d^2+h^2)^{3/2}>d^3$。

沿展开线段，$|p+tx|^2=d^2+t^2h^2$，故最小距离恰为 $d$。命题 1.2 的第一条估计直接给出 $|E_p(hv)|\le 12\mu h^2/d^4$，不必用球内距离的下界来替代 $d$。

最后，对精确位移曲线使用命题 1.5 证明中的求导恒等式。同速释放给出 $L'(0)=0$，且
$$
L''(0)=\frac{hv\cdot A_p(hv)}{h}
=-\frac{\mu h}{(d^2+h^2)^{3/2}}<0.
$$
二阶 Taylor 公式说明两点起初靠近。径向分量虽然非零，却不进入这一次的长度二阶导数。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 记 $u=a(n+\sqrt2\,v)$、$k=\mu/|p|^3$。由命题 1.4，
$$
T_pu=ka(2n-\sqrt2\,v),\qquad
u\cdot T_pu=0,\qquad |T_pu|^2=6k^2a^2.
$$
因为 $T_p$ 是常矩阵且 $x$ 为 $C^2$，方程 $\ddot x=T_p x$ 的右端也是 $C^2$，所以 $x$ 为 $C^4$。由方程和初值，$x''(0)=T_pu$、$x^{(3)}(0)=0$、$x^{(4)}(0)=T_p^2u$。逐分量 Taylor 展开得
$$
x(t)=u+\frac{t^2}{2}T_pu+\frac{t^4}{24}T_p^2u+o(t^4).
$$
取长度平方。由于 $T_p$ 对称，$u\cdot T_p^2u=|T_pu|^2$，所以
$$
\begin{aligned}
|x(t)|^2-|u|^2
&=t^2(u\cdot T_pu)
+t^4\left(\frac14|T_pu|^2+\frac1{12}u\cdot T_p^2u\right)+o(t^4)\\
&=2k^2a^2t^4+o(t^4).
\end{aligned}
$$
二阶项消失，最低次非零项是正的四阶项。距离在充分小的正时间内比初始距离大。这是固定梯度的线性模型中的结论，不是用来判断精确点质量场在临界方向上的高阶效应。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 以边向量为列组成矩阵 $X(t)=[x_1(t),x_2(t),x_3(t)]$。初始三边非零且正交，故 $X(0)$ 可逆。由初速度为零和二阶方程，对每一列作二阶 Taylor 展开，得到
$$
X(t)X(0)^{-1}=I+\frac{t^2}{2}T_p+o(t^2),
$$
其中矩阵余项按各分量理解。用行列式的按列多线性展开：只替换第 $i$ 列时，二阶项是 $\tfrac12 t^2(T_p)_{ii}$，因为恒等矩阵的其余列只留下替换列的第 $i$ 个分量；替换两列或更多列的项都是 $o(t^2)$。故
$$
\det(X(t)X(0)^{-1})=1+\frac{t^2}{2}\operatorname{tr}T_p+o(t^2)=1+o(t^2),
$$
最后一步用命题 1.4。这个行列式在零时刻附近为正，所以它就等于 $V(t)/V(0)$，从而 $V(t)=V(0)+o(t^2)$。

若三边沿三个特征方向，记对应特征值为 $\lambda_i$，则按练习 1.3 中从常矩阵方程得到的四阶展开，
$$
x_i(t)=L_i\left(1+\frac{\lambda_i}{2}t^2+\frac{\lambda_i^2}{24}t^4\right)e_i+o(t^4).
$$
代入行列式，这三个括号相乘给出到四阶为止的体积比。四阶系数是
$$
\frac1{24}\sum_i\lambda_i^2+\frac14\sum_{i<j}\lambda_i\lambda_j.
$$
由命题 1.4，三个特征值为 $2k,-k,-k$，其中 $k=\mu/|p|^3$。平方和为 $6k^2$，两两乘积之和为 $-3k^2$，故
$$
\frac{V(t)}{V(0)}=1-\frac12 k^2t^4+o(t^4).
$$
体积在这些初始条件下并不恒定。零迹消去的是这里的二阶项，并不消去四阶项。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 两侧相减时，定义 1.1 中的共同加速度 $g(p)$ 抵消。因 $0<R<d$，两个位置分别是 $(d+R)n$、$(d-R)n$，均在从月球出发的同一条射线上。因此
$$
\begin{aligned}
(A_p(Rn)-A_p(-Rn))\cdot n
&=GM_{\text{月}}\left(\frac1{(d-R)^2}-\frac1{(d+R)^2}\right)\\
&=\frac{4GM_{\text{月}}R}{d^3}(1-q^2)^{-2}.
\end{aligned}
$$
除以 $g_{\text{地}}$，精确比值为 $4(M_{\text{月}}/M_{\text{地}})q^3(1-q^2)^{-2}$。由命题 1.4，两个一阶加速度分别为 $2GM_{\text{月}}Rn/d^3$ 和它的相反向量，所以一阶比值为 $4(M_{\text{月}}/M_{\text{地}})q^3$。

以一阶值作分母，两个比值的相对差为
$$
(1-q^2)^{-2}-1=\frac{2q^2-q^4}{(1-q^2)^2}>0.
$$
当 $q=1/60$ 时，分子小于 $2/3600$，分母大于 $(9/10)^2>4/5$，故相对差小于 $1/1440<1/1000=0.1\%$。这是两侧加速度作差后的一阶误差比较，不是任一侧的水位误差。

</div>

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 按定义 2.1 后的振幅、相位换算，$(a,b)=(1,1)$ 给出 $R_1=\sqrt2$、$\phi_1=\pi/4$；$(c,d)=(0,-1)$ 给出 $R_2=1$、$\phi_2=3\pi/2$。因此
$$
h(t)=2+\sqrt2\cos(x(t)-\pi/4)+\cos(2x(t)-3\pi/2).
$$
因为 $x(3)=\pi/4$，两项余弦分别为 $1$ 和 $-1$，所以 $h(3)=1+\sqrt2$。

从 $t$ 到 $t+12$，日潮相位增加 $\pi$，其余弦、正弦都变号；半日潮相位增加 $2\pi$，两项都不变。基线也不变。因此
$$
h(t+12)-h(t)=-2\bigl(\cos x(t)+\sin x(t)\bigr).
$$
差中只留下日潮成分的负二倍。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 取 $f_1=1/24$、$f_2=1/12$。命题 2.5 中要检查的四个数是
$$
2f_1\Delta=\frac{\Delta}{12},\qquad
2f_2\Delta=\frac{\Delta}{6},\qquad
(f_2-f_1)\Delta=\frac{\Delta}{24},\qquad
(f_2+f_1)\Delta=\frac{\Delta}{8}.
$$
当 $\Delta=5$ 或 $7$ 时，这四个数都不是整数，且 $n\ge5$，故设计矩阵满列秩，系数可辨识。当 $\Delta=6$ 时，$\Delta/6=1$，故不能辨识。

在后一情形中，半日潮的相位为 $2x(t_j)=\pi/6+\pi j$。对应的余弦、正弦读数分别为 $(-1)^j\sqrt3/2$ 和 $(-1)^j/2$。因此取
$$
(\delta\mu,\delta a,\delta b,\delta c,\delta d)=(0,0,0,1,-\sqrt3)
$$
时，水位增量逐行都是 $(-1)^j(\sqrt3/2-\sqrt3/2)=0$。这也说明了即使这两列都不为零，它们仍可能线性相关。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 相差 $24$ 小时整数倍的时刻，其 $x(t)$ 相差 $2\pi$ 的整数倍，按定义 2.1 对应同一行。若不足五个模 $24$ 不同的时刻，去掉重复行后至多有四行，而齐次方程并未改变。依命题 2.2，五列不可能线性无关。

反过来，设有至少五个模 $24$ 不同的时刻，并设一组系数使 $h(t)$ 在所有采样时刻都为零。令 $z=e^{\mathrm i x(t)}$。由 $\cos x=(z+z^{-1})/2$、$\sin x=(z-z^{-1})/(2\mathrm i)$，半日潮项则用 $z^2$ 和 $z^{-2}$，得到
$$
z^2 h(t)=\frac{c-\mathrm i d}{2}z^4+\frac{a-\mathrm i b}{2}z^3
+\mu z^2+\frac{a+\mathrm i b}{2}z+\frac{c+\mathrm i d}{2}.
$$
不同的模 $24$ 时刻给出不同的 $z$。右侧是次数至多为四的多项式，却有至少五个不同的零点。由命题 2.5 证明中的多项式零点计数，它只能是零多项式。对照各次系数，得 $\mu=a=b=c=d=0$。故齐次系统只有零解，再由命题 2.2 可知系数可辨识。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 两个分量的周期都整除 $24$ 小时，所以模型必有 $h(0)=h(24)$。设这个公共值为 $w$，则首尾两项贡献的误差平方和是
$$
(w-2)^2+(w-4)^2=2(w-3)^2+2\ge2.
$$
其余四项的误差平方都非负，所以总误差平方和至少为 $2$。取
$$
\widehat h(t)=2+\cos x(t).
$$
它在首尾给出 $w=3$，在 $4,8,12,16$ 小时依次给出 $5/2,3/2,1,3/2$，与读数完全相同。因此它达到下界，最小误差平方和是 $2$。

前五个时刻恰是五次间隔为 $4$ 小时的采样。两个互异频率都满足 $0<f_k\Delta<1/2$，故按命题 2.5，前五行已经满列秩。加入第六行不会引入新的非零齐次解，故按命题 2.2，拟合系数唯一。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 把系数的改变量记为 $(\delta\mu,\delta a,\delta b,\delta c,\delta d)$。由例 2.4，在原来的五个时刻，水位增量可写为 $\delta\mu+U\cos x(t)+V\sin x(t)$，其中 $U=\delta a+\delta c$、$V=\delta b-\delta d$。这些时刻的相位模 $2\pi$ 只有 $0,2\pi/3,4\pi/3$ 三种。要求增量为零，得到
$$
\delta\mu+U=0,\qquad
\delta\mu-\frac U2+\frac{\sqrt3}2 V=0,\qquad
\delta\mu-\frac U2-\frac{\sqrt3}2 V=0.
$$
后两式相减得 $V=0$，再与首式联立，得 $\delta\mu=U=0$。反过来，这三个量为零也足以使原来五处的水位不变。所以全部允许的系数增量恰是 $(0,A,B,-A,B)$，其中 $A,B\in\mathbb R$；相应的水位增量为
$$
K(t)=A\bigl(\cos x(t)-\cos(2x(t))\bigr)
+B\bigl(\sin x(t)+\sin(2x(t))\bigr).
$$

只在一个时刻补测，要求 $K(t)=0$ 只增加一条关于 $A,B$ 的齐次线性方程，总有非零解。由命题 2.2，一条补测不足以恢复可辨识性。

在 $t=36$ 小时时，$x(t)$ 模 $2\pi$ 等于 $\pi$，故 $K(36)=-2A$。这一条补测要求 $A=0$，却仍允许两个正弦系数同时增加任意的 $B$。再取 $t=44$ 小时，此时 $x(t)$ 模 $2\pi$ 等于 $5\pi/3$，有 $\sin x(t)+\sin(2x(t))=-\sqrt3$。在 $A=0$ 的条件下，$K(44)=0$ 就要求 $B=0$。两条补测合起来使齐次方程只剩零解，因此恢复了可辨识性。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 由初始静止，$p(t)=0$ 对 $t\le0$ 成立。命题 3.3 给出 $p(t)=f(t)-p(t-\tau)$。反复代入，直到延迟后的时间不大于零，得
$$
p(t)=\sum_{j\ge0}(-1)^j f(t-j\tau),\qquad
\eta(L,t)=2\sum_{j\ge0}(-1)^j f(t-s-j\tau).
$$
在每个固定时刻只有有限项可能非零。因 $d<\tau$，不同项的时间窗不重叠。前三个窗口依次为
$$
(s,s+d),\qquad(s+\tau,s+\tau+d),\qquad
(s+2\tau,s+2\tau+d).
$$
在第 $j+1$ 个窗口内，水位就是 $2(-1)^j f(t-s-j\tau)$：三个脉冲依次为延迟后的两倍原信号、反号的两倍原信号、同号的两倍原信号。

这些信号确能由行波实现：取 $w_+(x,t)=p(t-x/c)$，$w_-(x,t)=p(t-(2L-x)/c)$。它们满足 (3.2)，按命题 3.2 的换算式相加、相减即满足 (3.1)；在闸前两支相等，在口门两支之和为 $f$。特别地，$t\ge d$ 时口门两支水位分量之和为零，不要求每一支都为零。返波在这里反号后仍会再向闸前传播。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 按 (3.6)，$|1/\cos(kL)|=\sqrt2$。在 $0<kL<\pi$ 内，$\cos(kL)=1/\sqrt2$ 或 $-1/\sqrt2$，所以 $kL=\pi/4$ 或 $3\pi/4$。反相要求复响应比为负，故取 $kL=3\pi/4$，此时 $B=-\sqrt2\,a$。

水位节点满足 $\cos(k(L-x))=0$。由于 $k(L-x)$ 的取值范围是 $[0,3\pi/4]$，只有 $k(L-x)=\pi/2$ 这一种可能，给出 $x=L/3$。在该点，(3.6) 中的正弦因子为 $1$，所以
$$
|U(L/3)|=\frac cH|B|=\frac{\sqrt2\,ac}{H}.
$$
水位分量在这里相消，流速分量却没有相消。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 令 $t_m=t_0+m\tau$。由 (3.7)，$\omega_n\tau=(2n+1)\pi$，故 $f(t_m)=(-1)^m f(t_0)$。对 $m\ge1$，命题 3.3 的回程式给出
$$
(-1)^m p(t_m)=(-1)^{m-1}p(t_{m-1})+f(t_0).
$$
逐步相加，再用同一命题的闸前水位公式，得
$$
\eta(L,t_0+s+m\tau)=2(-1)^m\bigl(p(t_0)+m f(t_0)\bigr).
$$
$f(t_0)\ne0$，故这列水位的绝对值无界。初始状态能改变 $p(t_0)$，却消不掉随 $m$ 增长的那一项。

一个具体选择是 $p(t)=(t/\tau)f(t)$，先在全时间轴上定义。因 $f(t-\tau)=-f(t)$，有
$$
p(t)+p(t-\tau)=\frac{t}{\tau}f(t)-\frac{t-\tau}{\tau}f(t)=f(t).
$$
照练习 3.1 题解，用 $p(t-x/c)$ 和 $p(t-(2L-x)/c)$ 构造两支行波，就得到满足方程与两端条件的解，再将它限制到 $t\ge0$ 即可。这个解不是从静水启动的，也不具有周期性。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 令 $\theta=\omega L/c$。线性方程和边界条件可在两个频率上分别比较系数。由于两个口门分量都非零，命题 3.6 要求两个频率均非共振，且两个复响应比分别为 $1/\cos\theta$、$1/\cos(2\theta)$。

第一个比为 $2$，要求 $\cos\theta=1/2$，于是
$$
\cos(2\theta)=2\cos^2\theta-1=-\frac12 .
$$
第二个比只能是 $-2$，不可能也是正的 $2$。若只知道两个比的模，$\theta=\pi/3$ 就与这些振幅数据相容。这两种判断的区别在于：幅值数据看不出第二个频率在闸前是否反相。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 周期解满足 $E(T)=E(0)$。把命题 3.8 的 (3.9) 在一周期内积分，得到
$$
gH\int_0^T f(t)u(0,t)\,dt
=rH\int_0^T\int_0^L u(x,t)^2\,dx\,dt .
$$
若右端为零，由 $u$ 连续且 $rH>0$，$u$ 必须在整个时空矩形上为零。水量方程随后给出 $\eta_t=0$，这使口门的 $f$ 成为常数。所以 $f$ 非常数时，左端严格为正。

若有两个 $T$ 周期解，它们的差也满足同一组线性方程与封闭端条件，但口门水位为零。对差解用上面的周期积分，左端为零，故差解的流速处处为零。再用 (3.8)，差解的水位满足 $g\eta_x=0$，且在口门为零，所以整条水道上的水位差也为零。由此得到至多一个周期解，而不是至少一个：能量论证约束了已有的周期解，并未构造它。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解答。** 没有空间导数，所以 $\eta_t=0$，而速度只满足 $u_t=fv$、$v_t=-fu$。解为
$$
\eta=\eta_0,\qquad
u=u_0\cos(ft)+v_0\sin(ft),\qquad
v=v_0\cos(ft)-u_0\sin(ft).
$$
代回可核对初值与两条速度方程；线性 ODE 的唯一性确定这一均匀解。非零速度的模保持 $\sqrt{u_0^2+v_0^2}$，方向角改变 $-ft$，所以 $f>0$ 时顺时针、$f<0$ 时逆时针，周期为 $2\pi/|f|$；零速度不转动。由于涡度为零，$Q=-(f/H)\eta_0$ 恒定。能量密度为 $(g\eta_0^2+H(u_0^2+v_0^2))/2$，也恒定。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解答。** 波数大小 $K=\sqrt{3^2+4^2}=5$，波速 $c=2$，故正频率 $\omega=\sqrt{1+4\cdot25}=\sqrt{101}$。式 (4.5) 给出
$$
U_{\parallel,0}=\sqrt{101}/5,\qquad
U_{\perp,0}=-i(-1)\frac{U_{\parallel,0}}{\sqrt{101}}=i/5 .
$$
垂直分量在复数表示中相较平行分量多出正的四分之一周相位；这里时间因子固定为 $e^{-i\omega t}$。相速大小为 $\sqrt{101}/5$，群速度是 $c^2\mathbf k/\omega=(12,16)/\sqrt{101}$，大小 $20/\sqrt{101}<2$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解答。** 初始涡度为 $\partial_x(V\sin(kx))=kV\cos(kx)$，所以 $Q=kV\cos(kx)$。令 $\Omega^2=f^2+c^2k^2$、$B=fHkV/\Omega^2$。由 (4.4)，平衡水位为 $-B\cos(kx)$。完整水位在 $t=0$ 为零，且 $\eta_t(0)=0$，因此振荡部分为 $B\cos(\Omega t)\cos(kx)$，即
$$
\eta=B\bigl(\cos(\Omega t)-1\bigr)\cos(kx).
$$
水量方程确定这个模态的 $u$，再由 $v_t=-fu$ 并用初值确定 $v$：
$$
u=\frac{fV}{\Omega}\sin(\Omega t)\sin(kx),\qquad
v=\frac{V}{\Omega^2}\bigl(c^2k^2+f^2\cos(\Omega t)\bigr)\sin(kx).
$$
由于只有同一个非零波数，水量方程并未留下一个均匀的 $u$ 分量。恢复公式 (4.6) 保证这两个分量也满足另一条动量方程。直接计算 $\zeta=\partial_x v$；减掉 $(f/H)\eta$ 后，分子中的 $f^2\cos(\Omega t)$ 消去，只剩 $c^2k^2+f^2=\Omega^2$，得到 $Q=kV\cos(kx)$，与初值完全一致。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解答。** 当 $f=0$ 且 $K=|\mathbf k|>0$，沿波数方向和平行于等相位线的方向仍可分开。前者与水位满足 $E'+iHK U_\parallel=0$、$U_\parallel'=-igK E$；后者满足 $U_\perp'=0$。若为静止模态，前两式迫使 $E=0,U_\parallel=0$，但 $U_\perp$ 可任意，此速度的散度为零。若频率非零，则横向系数必须为零，而 $E''+c^2K^2E=0$ 给出两个频率 $\omega=\pm cK$。两者都有非零纵向速度，关系为 $U_{\parallel,0}=\omega E_0/(HK)$。若 $\mathbf k=0$，所有空间导数都消失，三项时间导数均为零，任意均匀水位和均匀速度都可静止，没有非零频率的均匀模态。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解答。** 由于 $\mathbf U_{\rm b}=(g/f)J\nabla\eta_{\rm b}$，速度交叉项可写成
$$
H\int \mathbf U_{\rm b}\cdot\mathbf U_{\rm w}\,d\mathbf x
=\frac{Hg}{f}\int(-\partial_y\eta_{\rm b}\,u_{\rm w}
                   +\partial_x\eta_{\rm b}\,v_{\rm w})\,d\mathbf x.
$$
对两项分别沿 $y,x$ 分部积分；周期对边上的边界项相消，得 $-(Hg/f)\int\eta_{\rm b}(v_{{\rm w},x}-u_{{\rm w},y})\,d\mathbf x$。零位涡条件就是 $v_{{\rm w},x}-u_{{\rm w},y}=(f/H)\eta_{\rm w}$，故该积分等于 $-g\int\eta_{\rm b}\eta_{\rm w}\,d\mathbf x$，与水位交叉项抵消。这是积分意义的正交，不要求每个点的交叉能量分别为零。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** 模态方程不变，仍有 $\omega=\varepsilon ck$、$U=(\varepsilon c/H)Y$、$Y(y)=Y(0)e^{-\varepsilon f y/c}$，其中 $\varepsilon=\pm1$。但在 $y\to-\infty$ 的衰减要求 $-\varepsilon f>0$，所以 $\varepsilon=-\operatorname{sgn}(f)$。沿岸速度为 $-\operatorname{sgn}(f)c$，横向振幅因子为 $e^{y/R_d}$。当 $f>0$，波沿负 $x$ 传播，陆地 $y>0$ 位于朝向负 $x$ 的右侧。以离岸距离 $|y|$ 计，指数衰减长度仍是 $R_d$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 根据 (5.4)，宽度 $W$ 内的能量分数是 $1-e^{-2W/R_d}$。对于指定分数 $\beta\in(0,1)$，解得 $W_\beta=(R_d/2)\ln(1/(1-\beta))$，在这条位置的振幅比是 $e^{-W_\beta/R_d}=\sqrt{1-\beta}$。故半数能量需 $(R_d/2)\ln 2$，该位置振幅比为 $1/\sqrt2$；九成能量需 $(R_d/2)\ln10$，振幅比为 $1/\sqrt{10}$。当 $R_d=200\,\mathrm{km}$ 时，两宽度约为 $69.3\,\mathrm{km}$ 与 $230.3\,\mathrm{km}$。振幅降到一半的位置与累计能量达到一半的位置不同。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 设沿岸相速为 $V_{\rm p}$，则 $\omega=kV_{\rm p}$。水量方程给出沿岸流速的复振幅是水位复振幅的 $V_{\rm p}/H$ 倍；沿岸动量方程进一步要求 $V_{\rm p}^2=gH=c^2$。由指定的横向指数，$\eta_y=-\eta/L$。垂岸动量方程要求 $fV_{\rm p}/H=g/L$，故 $fV_{\rm p}>0$ 且 $L=c/|f|$。这正好确定唯一允许的传播方向和宽度。相反，满足这些条件时直接代入 (5.1) 即得解，因此也充分。

给定沿正 $x$ 方向的相速为 $15\,\mathrm{m\,s^{-1}}$，模型要求 $c=15\,\mathrm{m\,s^{-1}}$、$f>0$。于是
$$
H=c^2/g=22.5\,\mathrm m,\qquad
f=c/R_d=15/(150000)\,\mathrm{s^{-1}}=10^{-4}\,\mathrm{s^{-1}}.
$$
这是单层常深模型内由波速与衰减长反推的值，并不说明不规则岸线上的实测水深可这样直接读出。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 式 (5.5) 给出
$$
\begin{aligned}
e&=\tfrac g2\bigl[(\eta_0+\eta_W)^2+(\eta_0-\eta_W)^2\bigr]
  =g(\eta_0^2+\eta_W^2),\\
F_x^{\rm energy}&=gH\eta u
  =sc\,g(\eta_0+\eta_W)(\eta_0-\eta_W)
  =sc\,g(\eta_0^2-\eta_W^2).
\end{aligned}
$$
第二式的 $F_x^{\rm energy}$ 表示能量通量的 $x$ 分量，不是波形的导数。记 $P=F_0(x-sct)$、$M=F_W(x+sct)$，两个指数平方在 $[0,W]$ 上的积分都为 $(R_d/2)(1-e^{-2W/R_d})$。因此断面能量和通量分别为
$$
\frac{gR_d}{2}(1-e^{-2W/R_d})(P^2+M^2),\qquad
\frac{scgR_d}{2}(1-e^{-2W/R_d})(P^2-M^2).
$$
若 $|P|=|M|$，净通量为零；若共同的绝对值非零，断面能量仍严格为正。相反方向携带的能量抵消的是通量，不是能量密度。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 由于 $f>0$，传播方向始终为正 $x$，而 $R_d=c/f\to\infty$。固定 $(x,y,t)$，$e^{-y/R_d}\to1$，故固定岸边振幅时，水位趋于 $F(x-ct)$。在 $F(x-ct)\ne0$ 的断面，能量为 $gR_d F(x-ct)^2/2$，趋于无穷；若 $F(x-ct)=0$，该断面能量始终为零。趋于无穷的是横向积分，并非点上的水位。

若把岸边波形乘 $\sqrt{2/(gR_d)}$，固定点上的水位趋于零，而 (5.4) 的断面能量恒为 $F(x-ct)^2$。在非零能量断面，固定宽度 $W$ 内所占分数 $1-e^{-2W/R_d}$ 趋于零。于是有限断面能量不是在某个固定离岸位置变大，而是分布到越来越宽的横向范围；不能把逐点趋零误读为断面能量也趋零。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解。** 梯度给
$$
-\nabla U_2(x)=\frac{\mu}{D^3}\bigl[3(\nu\cdot x)\nu-x\bigr].
$$
在 $R\nu$ 处为 $2\mu R\,\nu/D^3$，在 $-R\nu$ 处为 $-2\mu R\,\nu/D^3$，分别沿各自位置的球面径向向外。在 $Ru$ 且 $u\perp\nu$ 处为 $-\mu R u/D^3$，径向向内。两处沿天体轴的点有同样的二次势低值，用恢复项 $g\eta$ 补足等势时正好需要抬高，因此两个高点相容；不能用没先减共同下落的外天体加速度来判断这种对称性。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解。** 最高为 $A_*$、最低为 $-A_*/2$，相差 $3A_*/2$。海面高于平均处满足 $|\nu\cdot u|>1/\sqrt3$。以 $\nu$ 为极轴，令 $z=\nu\cdot u$，单位球面在 $[z,z+dz]$ 条带的面积为 $2\pi\,dz$（从极角面积元换元）。故两个球冠总面积为 $4\pi(1-1/\sqrt3)$，占比 $1-1/\sqrt3$。零平均说的是高度积分为零，正、负部分的面积并不需要相等。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解。** $s=\sqrt2/4,\ c=\sqrt6/4$，因此 $s^2=1/8,\ c^2=3/8,\ sc=\sqrt3/8$。代入式（6.3），常数项为 $-1/32$，一次项系数 $3\sqrt3/8$，二次项系数 $9/32$，振幅比 $4\sqrt3/3$。这里 $0<s<c$，平方函数 $(s+c\cos h)^2$ 在 $h=0$ 附近随着 $\cos h$ 离开 $1$ 而下降，在 $h=\pi$ 附近随着 $\cos h$ 离开 $-1$ 也下降（这时括号为负，绝对值减小），所以两者都是局部高点，且 $h=0$ 更高。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解。** 赤道有 $s=0,c=\cos\delta$，故
$$
\eta/A_*=\tfrac34\cos^2\delta-\tfrac12+\tfrac34\cos^2\delta\cos2h.
$$
$|\delta|<\pi/2$ 使二次项系数非零，故一整圈有 $h=0,\pi$ 两个高点（端点按模 $2\pi$ 算）。北极有 $s=\sin\delta,c=0$，故 $\eta/A_*=\tfrac32\sin^2\delta-\tfrac12$，不随时角变动；只有在 $\sin^2\delta=1/3$ 时正好为零。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解。** 设第一个天体的高度尺度为 $A_*$，由 $D^{-3}$ 次方律，第二个为 $A_*/8$。在赤道且两者赤纬为零时，各自的二次项振幅是其高度尺度的 $3/4$。时角差 $\pi/2$ 时，二次相位差为 $\pi$，所以合成二次项是 $(3A_*/4)(1-1/8)\cos2h=(21A_*/32)\cos2h$。若时角相同，则是 $(3A_*/4)(1+1/8)\cos2h=(27A_*/32)\cos2h$，振幅由 $21A_*/32$ 增至 $27A_*/32$。常数项在两种情况下不变，所以这里的抵消只说二次时角项。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 写 $k=m\pi/L,\ \omega=\sqrt{gH}k$。由 $\eta_m(0)=A$、$\dot\eta_m(0)=0$ 和齐次振子方程，
$$
\eta(x,t)=A\cos(kx)\cos(\omega t),\qquad
u(x,t)=\frac{A\omega}{Hk}\sin(kx)\sin(\omega t).
$$
速度系数由 $u_m=-\dot\eta_m/(Hk)$ 恢复。正弦在 $x=0,L$ 均为零，故不穿透；水位的空间余弦是一个非零编号模态，其整段积分为零，因此平均水位保持为零。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 式（7.3）给 $Q(2)=4/(-2i)=2i$，于是 $A=6,\delta=\pi/2$，稳态 $\eta(t)=6\sin(2t)$。$t=0$ 时外强迫在峰值，而水位过零、正在上升（$\dot\eta(0)=12$）；它是稳态相位，不是假定系统此刻从零速度启动。平均耗散为 $\gamma\sigma^2 A^2/2=72$。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 式（7.4）给 $\sigma_{\rm peak}=\sqrt{9-4/2}=\sqrt7$。此时 $|Q|=9/\sqrt{(9-7)^2+4\cdot7}=9/\sqrt{32}$。在 $\sigma=3$ 的固有频率处，$|Q|=9/(2\cdot3)=3/2$，比峰值小。峰位时分母的实部 $9-7=2$、虚部 $-2\sqrt7$，给滞后 $\arctan(\sqrt7)$；固有频率处实部为零、滞后为 $\pi/2$。振幅最大化比较的是模方，不能决定相位相同。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 按式（7.3），在 $e^{-i\sigma t}$ 约定下，水位的复振幅沿 $x$ 是
$$
a_0 Q_1(\sigma)\cos(\pi x/L)+\tfrac12 a_0 Q_2(\sigma)\cos(2\pi x/L),
\quad Q_m(\sigma)=\frac{\omega_m^2}{\omega_m^2-\sigma^2-i\gamma\sigma}.
$$
稳态为乘上时间因子后取实部，且平均为零。在 $x=L$，两个余弦分别为 $-1,1$，所以端点复振幅 $a_0[-Q_1(\sigma)+Q_2(\sigma)/2]$。实际幅值等于这个复数的模，只有两个带方向的复振幅同向时才是各自模的和；这里不同的模态响应相位和余弦符号都可能改变合成幅值。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 模态方程为 $\ddot\eta+\omega^2\eta=\omega^2 a_0\cos(\omega t)$。将 $\eta=(a_0\omega/2)t\sin(\omega t)$ 代入，二阶导数与 $\omega^2\eta$ 中含 $t$ 的项抵消，剩下所需的 $\omega^2a_0\cos(\omega t)$；它也满足 $\eta(0)=\dot\eta(0)=0$，由唯一性即为解。若外势只有空间常数项，则 $\Phi_x=0$，从零水位偏差、零速度出发毫无驱动。对充分光滑的解，也可把水量方程乘 $g\eta$、速度方程乘 $Hu$ 并积分：总二次能量的边界通量因两端速度为零而消失，初始能量零使解一直为零。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** $c=\sqrt{gH}$，宽度相同而水深四倍，故 $Y_2=2Y_1$。由 (8.4)，$R=-1/3$、$T=2/3$，反射水位分量相对入射反相。反射能流比例 $R^2=1/9$，透射比例 $(Y_2/Y_1)T^2=2(4/9)=8/9$，正好相加为一。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 从槽内入射到右端时，封闭条件是 $q=0$。由 (8.2)，$\widehat\eta_-=\widehat\eta_+$，反射比 $R=1$，端点水位振幅是入射的两倍。沿槽平均净能流为入射与返回之差，因两个振幅模相同而为零。若右端改为给定零水位，则 $\widehat\eta_-=-\widehat\eta_+$，反射比 $-1$，端点水位为零；平均净能流仍为零。两类端点均全反射，但水位相位不同。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 未归一的两侧入射水位记为 $a_1,a_2$，出射水位记为 $b_1,b_2$。接缝要求 $a_1+b_1=a_2+b_2$ 及 $Y_1(a_1-b_1)=Y_2(b_2-a_2)$。解线性方程后，改用 $\widetilde a_j=\sqrt{Y_j}a_j$、$\widetilde b_j=\sqrt{Y_j}b_j$，得到
$$
\binom{\widetilde b_1}{\widetilde b_2}
=\begin{pmatrix}R&U\\U&-R\end{pmatrix}
\binom{\widetilde a_1}{\widetilde a_2},
\qquad
R=\frac{Y_1-Y_2}{Y_1+Y_2},\quad
U=\frac{2\sqrt{Y_1Y_2}}{Y_1+Y_2}.
$$
$R^2+U^2=1$ 且两行内积为零，所以这个实矩阵作用于复振幅时也是幺正的，出射平方范数等于入射平方范数。乘共同的 $g/2$ 后正是两侧合计能流守恒。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 若 $\theta=\pi/2$，则 $Y_{\rm in}=Y_2^2/Y_3=36/18=2=Y_1$，故 $R=0$。若 $\theta=\pi$，$\sin\theta=0$、$\cos\theta=-1$，从 (8.5) 得 $Y_{\rm in}=Y_3=18$，左侧 $R=(2-18)/(2+18)=-4/5$。同一组槽段，在两种频率下看进去完全不同。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 分子分母同乘分母的共轭，分子实部为 $Y_3\cos^2\theta+Y_3\sin^2\theta=Y_3$；所以
$$
\operatorname{Re}Y_{\rm in}
=\frac{Y_3}{\cos^2\theta+(Y_3/Y_2)^2\sin^2\theta}>0 .
$$
由于 $|Y_1+Y_{\rm in}|^2-|Y_1-Y_{\rm in}|^2=4Y_1\operatorname{Re}Y_{\rm in}>0$，分母非零且 $|R|<1$。这一严格性使用了右槽 $Y_3>0$ 且右方没有入射波。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $\omega_H^2=g/(\mathcal I S)=4/16=1/4$，故角频率 $\omega_H=1/2$。方程中乘 $\dot\eta_b$ 的阻尼系数是 $\mathcal D/\mathcal I=1/4$；若把二阶方程的阻尼项写为 $2\gamma\dot\eta_b$，则 $\gamma=1/8$。当所给口门水位为零，(9.3) 得 $\dot E=-q^2/2$。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 两条水道分别满足 $\mathcal I\dot q_j+\mathcal Dq_j=g(\eta_o-\eta_b)$，而 $S\dot\eta_b=q_1+q_2$。设总流量 $q=q_1+q_2$，将两式相加再除以二，得到等效 $\mathcal I_{\rm eff}=\mathcal I/2$ 和 $\mathcal D_{\rm eff}=\mathcal D/2$，故无阻尼固有频率是 $\sqrt{2g/(\mathcal I S)}$，为单水道的 $\sqrt2$ 倍。两式相减则给
$$
q_1(t)-q_2(t)=(q_1(0)-q_2(0))e^{-t\mathcal D/\mathcal I}.
$$
当 $\mathcal D=0$ 时差值不衰减；它不进入盆内蓄量的变化。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** $\omega_H=1/2$、$g/Y=2$。在此频率，$Z=\mathcal D=g/Y$，故 $H_r=RH_i=0$，$\widehat q=2gH_i/(2+2)=2H_i$。由 $\widehat\eta_b=i\widehat q/(\sigma S)$，盆内振幅为 $iH_i/2$。入射平均能流 $gY|H_i|^2/2=4|H_i|^2$，而水道平均损失 $\mathcal D|\widehat q|^2/2=4|H_i|^2$，两者相同；盆内复振幅的模并不等于入射水位的模。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 写 $d=\mathcal D+g/Y$。吸收峰的分母是 $d^2$；恰为一半时，分母等于 $2d^2$，即 $|g/(\sigma S)-\mathcal I\sigma|=d$。函数 $g/(\sigma S)-\mathcal I\sigma$ 从正无穷严格降到负无穷，故两符号各给一个正根：
$$
\sigma_-=\frac{\sqrt{d^2+4\mathcal I g/S}-d}{2\mathcal I},
\qquad
\sigma_+=\frac{\sqrt{d^2+4\mathcal I g/S}+d}{2\mathcal I}.
$$
差为 $d/\mathcal I$，乘积为 $g/(\mathcal I S)=\omega_H^2$。$\mathcal D=0$ 时吸收恒零，不会用半峰值定义这组频率。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 停止入射后，$\eta_b$ 满足 $\mathcal I\ddot\eta_b+(\mathcal D+g/Y)\dot\eta_b+(g/S)\eta_b=0$。三个系数都正：若特征根为实数，和负、积正，所以都负；若为复共轭，实部等于根和的一半，即 $-(\mathcal D+g/Y)/(2\mathcal I)$。重根时多一个 $t$ 因子也不影响指数趋零。因此 $\eta_b\to0$ 且 $q=S\dot\eta_b\to0$。按 (9.3) 与 (9.4) 积分，能量末值为零，故
$$
\int_0^\infty(\mathcal D+g/Y)q(t)^2\,dt
=E(0)=\tfrac12\mathcal I q(0)^2+\tfrac12gS\eta_b(0)^2 .
$$
若水道没有损失，这份能量全部以离开口门的波流出。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**解 10.1。** 模平方为 $5+4\cos(\pi t/6+\pi)$。在 $t=0$ 已取到最小，之后最早的极大是相位到 $2\pi$ 时，即 $t=6$；若只数严格正时刻，第一次极小是 $t=12$。相邻峰差 $2\pi/(\pi/6)=12$。模的最小值为 $|2-1|=1$，两分量在反相时也不能完全抵消。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**解 10.2。** 相位角依次为 $-3\pi/4,-\pi/4,\pi/4,3\pi/4$。第一与第三、第二与第四的方向各相差 $\pi$，故四项相消，$c=0$。两列正交且单位，$G=I$，故最优扰动常数与条件数都为 $1$。任取观测扰动在列空间内，即达到范数不增的等号。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**解 10.3。** 两相位为 $\pm\pi/6$，$c=(e^{-i\pi/6}+e^{i\pi/6})/2=\sqrt3/2$。故 $\|Xv_+\|^2=1+\sqrt3/2$、$\|Xv_-\|^2=1-\sqrt3/2$。条件数是 $\sqrt{(2+\sqrt3)/(2-\sqrt3)}=2+\sqrt3$，其中用了 $(2+\sqrt3)(2-\sqrt3)=1$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**解 10.4。** 三相位为 $-\delta,0,\delta$，故 $c=(1+2\cos\delta)/3$，在零附近正。于是 $1-\rho=(2/3)(1-\cos\delta)=\delta^2/3+O(\delta^4)$。代入 (10.3) 得 $|\delta|^{-1}\sqrt3(1+O(\delta^2))$，这里取非零的 $\delta$ 趋向零。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**解 10.5。** 前一个跨度给 $\rho_\infty=2/\pi$，极限条件数 $\sqrt{(\pi+2)/(\pi-2)}$；后一个跨度给 $\rho_\infty=0$，极限条件数为 $1$。两个采样方案都令 $n\to\infty$，却在两个区间上分别平均半圈和一圈的相位；夹角的区别由跨度而不是样本数决定。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**解 11.1。** 居中后两相位为 $\pm\pi/4$，故 $\rho=1/\sqrt2$。最大方差 $\sigma^2/(1-1/\sqrt2)$，最小方差 $\sigma^2/(1+1/\sqrt2)$，二者之比 $(\sqrt2+1)/(\sqrt2-1)=3+2\sqrt2$。全给同一端只有一个相位，$\rho=1$；信息矩阵秩一，不能把两系数分别估计。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**解 11.2。** 忽略全局旋转和可能的共轭，$c=p+(1-p)e^{i\theta}$。平方展开是 $p^2+(1-p)^2+2p(1-p)\cos\theta$，从一减去它即得到题中公式。因 $\sin^2(\theta/2)>0$，$p(1-p)$ 的唯一最大值在 $p=1/2$，故 $\rho$ 唯一最小、最大系数方差也最小。端点 $p=0,1$ 令设计不满秩。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**解 11.3。** 均值是 $T/2$，方差为 $(1/4+1/4)(T/2)^2=T^2/8$。居中后平均相位为 $(1+\cos(\theta/2))/2$，非负故等于 $\rho$。于是 $1-\rho=(1-\cos(\theta/2))/2=\theta^2/16+O(\theta^4)$。两端各半时 $1-\rho=1-\cos(\theta/2)=\theta^2/8+O(\theta^4)$，恰是前者两倍。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**解 11.4。** 令 $q=e^{2\pi i/3}$。两列是 $(1,q,q^2)$ 和 $(1,q^2,q)$，它们的平均都为 $(1+q+q^2)/3=0$。两列加权内积也等于该和除以三，两加权范数都为一。故 $W^{1/2}X$ 已与常数背景正交，投影不改变它，$G_{\rm res}=I$，两振幅都唯一。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**解 11.5。** 不同时刻使背景的常数列和时间列独立，$W$ 正权不改变其秩。有 $n$ 个复读数时，投影后空间最多为 $n-2$ 维；$n=3$ 时秩至多一。要保住两个独立振幅须 $n-2\ge2$，即至少四个点。四个点不是充分条件，例如在 $0,1,2,3$ 取角频率 $1$ 和 $1+2\pi$，两指数列完全重合，投影也不能把它们变成独立列。

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 静止波速为 $c_0=2$，水深九处有 $c=3$。简单波关系给 $u=2(c-c_0)=2$。两条特征速度为 $u+c=5$ 和 $u-c=-1$；$R_+=u+2c=8$，$R_-=u-2c=-4$，后者仍为全域指定的 $-2c_0$。虽然计算得左特征速度为负，该支不带独立的左行扰动，因为 $R_-$ 恒定。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 在 $X=1$ 时二倍频首项为 $-\tfrac34\epsilon^2\sin(2(T-1))$，在 $X=2$ 时为 $-\tfrac32\epsilon^2\sin(2(T-2))$。基频振幅首项皆为 $\epsilon$，故二倍频与基频的振幅比首项分别为 $3\epsilon/4$ 与 $3\epsilon/2$。用 $\tau=T-X$ 比较，相对基频两倍的相位，$-\sin2\tau=\cos(2\tau+\pi/2)$。频率翻倍意味着传播时间相位也翻倍，不应比较两个不同频率的原始钟面角。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 当 $s=3\pi/2$，$F=0,F'=1$，$\Lambda(0)=1,\Lambda'(0)=3/2$，所以该相位的距离是 $2/(3\epsilon)$，给 $X_*$ 上界。另一方面对所有 $F'>0$，有 $F'\le1$，而 $\Lambda(\epsilon F)^2/\Lambda'(\epsilon F)=2/3+O(\epsilon)$ 一致成立，因此每个正斜率的候选距离都至少为 $(2/3-C\epsilon)/\epsilon$。夹逼给 $X_*=\frac{2}{3\epsilon}(1+O(\epsilon))$；首项确定，不意味着最早相位精确等于 $3\pi/2$。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 由简单波条件 $c=c_0+u/2$，代 $h=c^2/g$ 得
$$
h(0,t)-h_0=\frac{c_0A}{g}\cos(\omega_0t)
 +\frac{A^2}{8g}\bigl(1+\cos(2\omega_0t)\bigr).
$$
第二项来自把指定的流速换成水深的平方关系，在入口就有常数与二倍频。式 (12.5) 所讨论的入口输入直接指定了单频水深，因此入口没有这项；二者的差别是边界量不同。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 对 $F=\sin$，$FF'=\tfrac12\sin2\tau$，故二倍频项为 $+\tfrac34 X\epsilon^2\sin(2(T-X))$。余弦变成正弦等价于把入口时钟平移 $\pi/2$；把余弦解式中的 $\tau$ 改为 $\tau-\pi/2$，基频变成正弦，二倍频的 $\sin(2\tau-\pi)$ 正好变号，同样得这个结果。模型的非线性系数和传播机制都没变。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 注意这里应在传播时钟 $\tau=T-X$ 上运算。先平方：
$$
F(\tau)^2=\tfrac58+\tfrac12\cos2\tau
           +\tfrac12(\cos\tau+\cos3\tau)+\tfrac18\cos4\tau .
$$
所以二阶修正为 $(3X\epsilon^2/4)$ 乘
$-\tfrac12\sin\tau-\sin2\tau-\tfrac32\sin3\tau-\tfrac12\sin4\tau$。相对于入口，频率一是差频、与第一个基频重合；频率二是频率一的倍频、与第二个基频重合；频率三、四则是新出现的和频与第二个倍频。重合项需要与原项作为同一个频率的两个相位分量来相加。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 差频为 $2\delta$，和频为二，由 (13.2) 振幅之比为 $\delta$（假定 $X>0$，入口点两个二阶传播修正都为零）。当 $\delta\to0$，差频项的前因子也趋零。若直接令两频率相等，平方中的差频余弦会变成常数；但修正取的是平方的导数，常数项恰被消去。因此没有可由该差频极限留下的常数水位偏移。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 由 (13.3) 先取 $\Psi(v)=v$ 再取 $\Psi(v)=v^2$，得平均为零、均方为 $\epsilon^2/2$，故均方根为 $\epsilon/\sqrt2$，都与位置无关。将截断式 $\epsilon\cos\tau-(3/4)X\epsilon^2\sin2\tau$ 平方再取平均，两频率的交叉项零，但第二项平方给 $9X^2\epsilon^4/32$。这是假如用截断式所得到的四阶项；实际三阶波形与一阶波形的乘积也在四阶，不能从只准到二阶的截断推断该四阶项代表真实增长。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** 时间分布由 (13.3) 不变。对入口，只需在一周期上数 $\cos s>a/\epsilon$ 的长度，两个区间合长 $2\arccos(a/\epsilon)$。除以 $2\pi$ 得所求比例 $\pi^{-1}\arccos(a/\epsilon)$。阈值严格在峰谷之间，达到等号的时刻集合在入口为零测集，传播后的时间分布同样在此值无原子，所以用严格或非严格不等号都给同一比例。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 每项余弦的长期平均为零，因为其积分原函数有界。平方时，两项各自的均方分别是 $\epsilon^2 A^2/2$ 与 $\epsilon^2 B^2/2$；交叉余弦积拆成和、差频，二者频率均非零，所以长期平均也为零。因此入口长期平均为零、均方为 $\epsilon^2(A^2+B^2)/2$。用 (13.4) 的长期结论，两数在传播后完全保留，不需假设两个分潮的周期可公度。

</div>


## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**解。** 速度公式化成 $c_\pm^2=gH(1\pm\sqrt r)$。在第一行应用 $h_2/h_1=c_\pm^2/(gH)-1$，得一组向量 $(1,\sqrt r)$ 和 $(1,-\sqrt r)$，代入第二行也满足特征方程。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**解。** 两厚度同乘 $s$ 时 $A$ 整体乘 $s$，故特征向量保持，平方速度乘 $s$、速度乘 $\sqrt{s}$。比例式的分子分母同时乘 $s$，所以 $\eta/\zeta$ 保持不变。这和只改变一层厚度不同，后者也可能改变振型。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**解。** 极限为 $g(H_1+H_2)$ 和零。能量中的势项 $g(\rho_2-\rho_1)\zeta^2/2$ 此时消失；在自由面不动时，界面变形没有来自密度差的回复力。零速并不是一个仍由该回复力产生、但传播慢到看不出的波。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**解。** 行进波 $h=q\,P(x-c_\pm t)$ 代入 $h_t+v_x=0$ 得 $\partial_x(v-c_\pm h)=0$，去掉常值流量便有 $v=c_\pm h$。又 $A h=c_\pm^2 h$，故 $\mathcal E=c_\pm^2 h^{\mathsf T}Wh$，$\mathcal F=c_\pm^3 h^{\mathsf T}Wh=c_\pm\mathcal E$。符号为向右，向左波的相应通量换号。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**解。** $\sqrt r=9/10$，故 $c_-^2=gH/10,\ c_+^2=19gH/10$，速度比 $c_-/c_+=1/\sqrt{19}$。振幅式给慢支 $\eta/\zeta=-1/9$，快支为 $19/9$。故慢支海面与界面反相且海面信号更弱，快支则同相。

</div>


## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 零频时 $fJq=-c^2\nabla z$，故 $q=(c^2/f)J\nabla z$，自动无散。平面 Fourier 分量上 $\xi=(c^2/f)\Delta z=-(c^2/f)|\boldsymbol k|^2z$，所以 $Q=-(f^2+c^2|\boldsymbol k|^2)z/f$。因前系数非零，唯有 $z=0$ 才有 $Q=0$，此时流量也为零。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 令正交方向为 $e=\boldsymbol k/|\boldsymbol k|$ 与 $Je$。质量式给 $q_\parallel=\omega z/|\boldsymbol k|$，横向动量式 $-i\omega q_\perp+f q_\parallel=0$ 给 $q_\perp/q_\parallel=-if/\omega$。当 $f\to0$，横向分量消失，频率绝对值趋于 $c_\pm|\boldsymbol k|$，恢复第十四章的外波和内波相速。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** $k_\pm=\sqrt3 |f|/c_\pm$，所以波长 $2\pi c_\pm/(\sqrt3 |f|)$，内外之比为 $c_-/c_+<1$。群速为 $(\sqrt3/2)c_\pm$，内外比同样为 $c_-/c_+$；相对于各自的非旋转波速都乘了 $\sqrt3/2$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** $\kappa_\pm=(\sqrt3/2)|f|/c_\pm$，下降到 $1/e$ 的距离为 $1/\kappa_\pm=2c_\pm/(\sqrt3|f|)$。由于 $c_-<c_+$，内模态的振幅衰减长度更短。此结论针对同一频率的体波受迫模式，并非某个摩擦系数的比较。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** 令 $Z$ 为厚度振幅，$k>0$。$Q_x=\omega Z/k$，$Q_y=-ifQ_x/\omega$。对实场时平均，$\overline{\mathcal F_x}=c^2\omega |Z|^2/(2k)$，而
$$
\overline{\mathcal E}=\frac{|Z|^2}{4}\left[c^2+\frac{\omega^2+f^2}{k^2}\right]
=\frac{\omega^2}{2k^2}|Z|^2
$$
由色散式得到。二者之比 $c^2 k/\omega$ 正是 $d\omega/dk$；若忽略 $Q_y$，在 $f\ne0$ 时便得不到正确结果。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $N^2-\omega^2=\omega^2-f^2=4$，故两个水平波数都取 $m=-2$。压力振幅等于 $(2/\sqrt5)W$，竖直平均通量为正。对色散式在固定 $m$ 时求偏导可见
$$
\partial_k\omega=\frac{(N^2-f^2)km^2}{\omega(k^2+m^2)^2},
$$
其符号等于 $k$ 的符号。竖直群速式的符号是 $-m$ 的符号，两个波都向上。两项分别把能量送往右上和左上，不会因为 $k$ 变号而换成向下。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 定义 $\Gamma=\sqrt{(\omega^2-f^2)(N^2-\omega^2)}/\omega$。按正负成对，$\pm k$ 各贡献 $a^2/4$，$\pm2k$ 各贡献 $b^2/4$，故
$$
\mathcal C=\frac{\Gamma |U|^2 k}{4}(a^2+2b^2).
$$
相位改变 $\pm2k$ 的复系数方向而不改模长，其与 $\pm k$ 的交叉乘积只在空间平均后消去。比如在 $x=0$，竖速与压力的复振幅分别为 $-2kUb\sin\phi$、$-\Gamma Ub\sin\phi$，所以本处时间平均通量是 $\Gamma k |U|^2 b^2\sin^2\phi$。当 $bU\ne0$ 时，这一点的通量的确随 $\phi$ 变化。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 两个波数 $\pm k$ 的有界根相同，为 $i\kappa$，其中
$$
\kappa=\frac{k\sqrt{4N^2-f^2}}{\sqrt3 f},
\qquad
\frac1\kappa=\frac{\sqrt3f}{k\sqrt{4N^2-f^2}} .
$$
两支压力与竖速共享同一纯虚比例 $-i(\omega^2-f^2)\kappa/(\omega k^2)$，故叠加后的压力和竖速复振幅逐点仍满足该比例。其乘积取共轭后是纯虚数，周期平均的实竖向压力功为零。若地形包含不同的 $|k|$，这一逐点推导不再直接适用，因为纯虚比例的数值可能不同；第十六章的双平均通量结论仍成立。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 由正交性 $S=\sum_{k\ne0}k^2|h_k|^2$。去掉通量的正常数 $C_0=|U|^2\sqrt{(\omega^2-f^2)(N^2-\omega^2)}/(2\omega)$ 后，要优化的是 $\sum_{k\ne0}|k|^{-1}(k^2|h_k|^2)$。每个非负斜率份额的系数在 $1/k_M$ 与 $1/k_1$ 之间，所以最小和最大通量依次是 $C_0S/k_M$ 与 $C_0S/k_1$，分别只在 $\pm k_M$ 与 $\pm k_1$ 有非零份额时取到（$M=1$ 时两种条件相同）。用单频余弦、调高度至 $S=a^2k_j^2/2$，两端都能实现；均值和平移相位不影响结果。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 令 $\tau=m/k$。由 $U_x=-\tau W$、$U_y=-ifU_x/\omega$、$B=-iN^2W/\omega$，
$$
\overline E=\frac{|W|^2}{4}
  \left(1+\tau^2+\frac{f^2\tau^2+N^2}{\omega^2}\right)
=\frac{|W|^2}{2}(1+\tau^2),
$$
其中第二个等号使用 $\omega^2(1+\tau^2)=N^2+f^2\tau^2$。通量除以此式得 $-(\omega^2-f^2)m/[\omega(k^2+m^2)]$；再用 $\omega^2-f^2=(N^2-f^2)k^2/(k^2+m^2)$，即
$$
\frac{\overline F_z}{\overline E}
=-\frac{(N^2-f^2)k^2m}{\omega(k^2+m^2)^2}
=\partial_m\omega.
$$
遗漏横向速度会在 $f\ne0$ 时将能量计少，故不能给出这个群速。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 两支的 $k$ 都为 $\ell$，$m_{\rm in}=r\ell$、$m_{\rm out}=-r\ell$。条件 $w=0$ 给 $W_{\rm out}=-W_{\rm in}$。又 $P=-a_\omega\tau W/\ell$，换支时 $\tau,W$ 同时反号，所以 $P_{\rm out}=P_{\rm in}$。水平振幅 $-\tau W$ 也换了两个符号，故在坡面同相相加，等于入射水平振幅的两倍。只有此处 $s=0$，非归一法向速度才正好等于竖直速度。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** $\ell>0$，故进、出支分别取 $\tau=2,-2$。当 $s=1/4$，有 $1+sr=3/2,\ 1-sr=1/2$，进、出波数为 $(2,4)$、$(6,-12)$，竖速比为 $-3$。出射的 $k>0,m<0$，群速向右上。当 $s=3/4$，有 $1+sr=5/2,\ 1-sr=-1/2$，对应 $(6/5,12/5)$、$(-6,12)$，竖速比为 $5$。出射群速转为左下，但法向分量仍向内。两例都有 $(1-sr)W_{\rm out}=-(1+sr)W_{\rm in}$；连同 $\tau_{\rm out}=-\tau_{\rm in}$ 代入 $-a_\omega\tau |D|^2/(2\ell)$，出射通量与入射通量之比都为 $-1$（这里比较非零入射波）。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** 习题 16.5 的计算给单支平均能量 $\overline E=(1+\tau^2)|W|^2/2$。两支的 $\tau^2$ 相同，所以能量比就是竖速振幅模长比的平方，即 $[(1+sr)/(1-sr)]^2$。按坡面投影计的群速大小为
$$
|c_z-sc_x|=\frac{(N^2-f^2)r}{\omega(1+r^2)^2|\ell|}
     (1+s\tau)^2.
$$
出射与入射的比为 $[(1-sr)/(1+sr)]^2$；若改成单位法向，两项同时除同一个 $\sqrt{1+s^2}$，比值不变。因此能量密度变大正好由法向传播变慢补偿，不意味着边界放大了能流。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 此时入射为 $\tau=-r$，出射为 $\tau=r$。入射的 $k=\ell/(1-sr)$ 的模趋于无穷，入射 $m=-rk$ 同样；反射波数趋于 $(\ell/2,r\ell/2)$。固定非零 $W_{\rm in}$ 时，$W_{\rm out}=-(1-sr)W_{\rm in}/(1+sr)$ 趋零，$D_{\rm in}=(1-sr)W_{\rm in}$ 也趋零，双方法向能流按 $|1-sr|^2$ 归零。若固定的是坡面上非零入射压力系数 $P_{\rm in}$，由 $P_{\rm in}=(a_\omega r/\ell)D_{\rm in}$ 知固定的是非零 $D_{\rm in}$；于是入射竖速模随 $|1-sr|^{-1}$ 增长，反射竖速趋于 $-D_{\rm in}/2$，两边能流保持非零而等量相反。在临界点本身，固定 $\ell<0$ 的入射根已不存在，两个极限都不提供该入射根。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 令 $J=\sqrt{1+s^2}$。逆变换是 $x=(\sigma-s\nu)/J,\ z=(s\sigma+\nu)/J$，故两支的弧长波数同是 $\ell/J$，法向波数是
$$
q_\tau=\frac{m-sk}{J}
=\frac{\ell(\tau-s)}{J(1+s\tau)},\qquad \tau\in\{r,-r\}.
$$
把两式相加得
$$
q_r+q_{-r}=-\frac{2s(1+r^2)\ell}{J(1-s^2r^2)}.
$$
$\ell\ne0,\ sr\ne1$，分母非零，故和为零当且仅当 $s=0$。只保持切向波数并不保证镜面反射；内波色散不是只依赖波数长度的圆对称色散。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**习题 18.1 解。** 从 $b=1/4$ 先到右壁的高度为 $Z_R=(5/4-1/4)/(3/2)=2/3$，因此右壁点为 $(11/12,2/3)$。顶点的 $x$ 坐标是 $1/4+(1/2)(2/3)=7/12$；再到左壁高度 $1-7/12=5/12$。故第一次回来 $b_1=5/12$，第二次用 $F(b)=b/3+1/3$ 得 $b_2=17/36$。每一圈的水平波数倍率三，且完整回到底面的方向与起点相同，故水平波数先为六、再为十八。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**习题 18.2 解。** 此时 $\kappa=(1+1/2)/(1-1/2)=3$，$F(b)=3b-1$，固定点为 $b_*=1/2$。右壁交点高度 $(3/4-1/2)/(1/2)=1/2$，对应横坐标一；顶面的 $x_T=3/4-1+(3/2)(1/2)=1/2$；左壁高度亦 $1/2$，底面返回坐标 $1/2<3/4$。每步均非角点，且连续性给固定点附近也有同样行程。但 $F(b)-b_*=3(b-b_*)$，一切非零小偏差在这一行程有效时都会放大三倍；闭合轨道是排斥的，并非吸引子。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**习题 18.3 解。** 取 $W=H,\sigma=0$，得 $Z_R=H-b\in(0,H)$、$x_T=H-b\in(0,H)$，故左壁高度 $b$，最后确实返回原底点。公式中 $\kappa=1$，所以 $F(b)=b$，完整一圈后水平波数大小不变。虽有一整段起点各自闭合，但两者间距再走一圈仍相同，不会共同靠向一条轨道。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**习题 18.4 解。** 向右上的候选右壁交点高度是 $(2-1/10)/(3/2)=19/15>H$，所以轮不到先右壁。到顶时 $x=b+H=11/10$，在顶的左右端 $0$ 与 $W+\sigma H=3/2$ 之间，故第一次实际碰到的是顶壁。代数式 (18.3) 若强代入得 $1/30-2/3=-19/30$，甚至落在盆外；错误来自它所推导的四次碰壁次序已经不适用，不能将越界值当成实际射线坐标。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**习题 18.5 解。** 对任意两个保持此行程的起点，仿射回归的常数项在相减时消失，因此 $\Delta b_n=\kappa^n\Delta b$。由沿坡相位条件右壁使水平波数的绝对值乘 $1/\kappa$，其他三壁只变号不改大小，故 $|k_n|=\kappa^{-n}|k_0|$。两者相乘是 $|k_n|\,|\Delta b_n|=|k_0|\,|\Delta b|$，在这一线性射线模型中保持不变。它是几何尺度与其共轭波数的互补，不是说加入黏性后振幅或能量也必不变。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**习题 19.1 解。** 当 $f=0$，$\omega=N|\cos\theta|$；题设对应 $|\cos\theta|=|\sin\theta|=1/\sqrt2$，所以 $C_\omega=N/\sqrt2$。角度固定后，它不随 $K$ 变，故 $K$ 加倍使传播用时 $\mathcal LK/C_\omega$ 加倍，而振幅指数的绝对值 $\nu\mathcal L K^3/C_\omega$ 成为原来的八倍。若论的是正比于振幅平方的能量，则在同一个 $K$ 下，衰减指数需再乘二；比较两个波数的倍数仍是八。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**习题 19.2 解。** 两次作用后 $\sqrt\kappa$ 的乘积为 $1/3$，输入波数缩为 $k/9$。指数由当前的 $k$ 和上一圈的 $k/3$ 分别贡献，所以
$$
(T^2b)(k)=\tfrac13 e^{-(14/27)|k|^3}\,b(k/9).
$$
长期 $k_c^3=(1-\kappa^3)/D=52/27$，长度尺度的立方相应为 $27/52$。一圈的几何增长三倍只给波数的变换；此前每圈的黏性损失发生在不一样的波数上，须按立方重新折算后相加。几何和不是只用最后一圈，也不是让每一圈都按最后波数扣同一笔。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**习题 19.3 解。** 作换元 $s=\kappa k$，有
$$
\|Tb\|_2^2=\int_{\mathbb R}e^{-2D|s/\kappa|^3}|b(s)|^2\,ds.
$$
指数因子除 $s=0$ 外严格小于一，而非零 $L^2$ 函数的平方积分不可能只集中在一个点上，所以严格下降。另一方面取 $b_\varepsilon=(2\varepsilon)^{-1/2}\mathbf1_{[-\varepsilon,\varepsilon]}$，其范数为一，输出范数平方至少为 $\exp[-2D(\varepsilon/\kappa)^3]$。当 $\varepsilon\downarrow0$，可使一步损失任意小，故算子范数为一。逐个向量的严格下降与整空间的统一严格收缩是两种条件。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**习题 19.4 解。** 记 $B=D/(1-\kappa^3)=1/k_c^3$，则
$$
T(e^{-B|k|^3})=\sqrt\kappa\,e^{-(D+\kappa^3B)|k|^3}
=\sqrt\kappa\,e^{-B|k|^3}.
$$
这个剖面恰是 $T$ 的一个本征函数，注入谱只沿该方向添振幅。故唯一的有界定常谱为 $A(1-\sqrt\kappa)^{-1}e^{-B|k|^3}$。与普通输入相比，此特殊输入不会混入新的形状，所以它只改变幅度，不改变截止。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**习题 19.5 解。** 由 $b(0)=0$ 与可微性，固定 $k$ 时有 $b(\kappa^n k)/\kappa^n\to b'(0)k$。因此将 $T^n b$ 除以 $\kappa^{3n/2}$ 后，点态极限是
$$
b'(0)\,k\,e^{-D|k|^3/(1-\kappa^3)} .
$$
若 Lipschitz 常数为 $L$，则每个归一化谱在 $n\ge1$ 时被 $L|k|e^{-D|k|^3}$ 控制，因为几何和至少为一。这一上界与其平方皆可积，所以 $L^1$ 和 $L^2$ 也收敛。若原频谱偏离零的第一个非零量是斜率，衰减系数确实多出一份 $\kappa^n$，而截止立方因子不变。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**20.1 解。** 采用 $e^{-\mathrm i\omega t}$ 时间因子，$U=2,V=\mathrm i$。所以
$$
 C_+=\frac{2+\mathrm i(-\mathrm i)}2=\frac32,\qquad
 C_-=\frac{2+\mathrm i\cdot\mathrm i}2=\frac12.
$$
两转动幅值为 $r_+=3/2,r_-=1/2$，长半轴 $A=2$、带符号短半轴 $B=1$，故逆时针旋转。实矩阵 $M=\operatorname{diag}(2,1)$、行列式为二，所以有向面积为 $2\pi$（这里的面积位于速度坐标平面）。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**20.2 解。** $U=1,V=-2\mathrm i$，计算得
$$
 C_+=\frac{1+\mathrm i(2\mathrm i)}2=-\frac12,\qquad
 C_-=\frac{1+\mathrm i(-2\mathrm i)}2=\frac32.
$$
故 $r_+=1/2,r_-=3/2$，长半轴为二，带符号短半轴为负一，短半轴长度为一。由于负旋转分量更大，轨迹顺时针旋转；这也可由 $M=\operatorname{diag}(1,-2)$ 的负行列式核对。长轴为南北方向。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**20.3 解。** 此时
$$
 (u,v)=(1,2)(\cos\theta+\sin\theta)
 =\sqrt2\,(1,2)\cos(\theta-\pi/4).
$$
所以轨迹沿向量 $(1,2)$ 所在的直线，半长度为 $\sqrt2\sqrt5=\sqrt{10}$；长轴的单位方向可取 $(1,2)/\sqrt5$。矩阵 $M=\begin{pmatrix}1&1\\2&2\end{pmatrix}$，秩一，故短半轴零。周期速度协方差由 (20.5) 给出
$$
 \Gamma=\tfrac12MM^{\mathsf T}=\begin{pmatrix}1&2\\2&4\end{pmatrix}.
$$
两个本征值为五和零，长半轴平方的一半为五，与前述半长度相符。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**20.4 解。** 两幅值为 $r_+=2,r_-=1$，故 $A=3,B=1$。系数极角分别为 $\alpha_+=\pi/3,\alpha_-=\pi/6$，由 (20.4)
$$
 \alpha=\frac{\pi/3+\pi/6}{2}=\frac\pi4,\qquad
 \delta=\frac{\pi/3-\pi/6}{2}=\frac\pi{12}.
$$
因此
$$
 w(t)=e^{\mathrm i\pi/4}
 [3\cos(\omega t+\pi/12)+\mathrm i\sin(\omega t+\pi/12)].
$$
长轴与东西方向夹角为 $\pi/4$（模 $\pi$），短半轴正值说明逆时针转动。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**20.5 解。** 两者的矩阵分别为 $M_1=\operatorname{diag}(3,2)$、$M_2=\operatorname{diag}(3,-2)$。故共同协方差是
$$
 \Gamma=\frac12\operatorname{diag}(9,4).
$$
第一条轨迹的有向面积为 $\pi\det M_1=6\pi$，第二条为 $\pi\det M_2=-6\pi$。两者的周期平均动能均为 $(9+4)/4=13/4$。协方差和动能没有保留时间旋转方向的信息，有向面积却有相反符号，明确区分逆时针与顺时针。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**21.1 解。** 当 $f=0$，直线驱动的两个旋转系数都为 $A/2$。稳态速度为
$$
 w_{\rm per}=\frac{A e^{\mathrm i\omega t}}{2(\gamma+\mathrm i\omega)}
 +\frac{A e^{-\mathrm i\omega t}}{2(\gamma-\mathrm i\omega)} .
$$
两个加项互为共轭，因此其和为实数。取实部并整理给
$$
 u(t)=\frac{A[\gamma\cos\omega t+\omega\sin\omega t]}{\gamma^2+\omega^2},\qquad
 v(t)=0.
$$
两个转动幅值均为 $A/(2\sqrt{\gamma^2+\omega^2})$，所以 $B=r_+-r_-=0$，速度椭圆退化成水平往复线段，半长度为 $A/\sqrt{\gamma^2+\omega^2}$。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**21.2 解。** $F_+=F_-=A/2=1$，所以
$$
 r_+=\frac1{\sqrt{1/4+4}}=\frac2{\sqrt{17}},\qquad
 r_-=\frac1{1/2}=2 .
$$
长半轴 $A_{\rm ell}=2+2/\sqrt{17}$，带符号短半轴 $B_{\rm ell}=2/\sqrt{17}-2<0$。因顺时针转动分量更大，整个速度椭圆为顺时针旋转，且自然转频与外驱动频率匹配。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**21.3 解。** 此时 $F_+=A,F_-=0$，周期解仅含正旋转分量：
$$
 w_{\rm per}(t)=
 \frac{A}{\gamma+\mathrm i(f+\omega)}e^{\mathrm i\omega t}
 =\frac{A}{\sqrt{\gamma^2+(f+\omega)^2}}
 e^{\mathrm i[\omega t-\arctan((f+\omega)/\gamma)]}.
$$
它是逆时针圆形速度轨迹，输出相位相对驱动滞后 $\arctan((f+\omega)/\gamma)$。当 $\omega\to f>0$ 时，分母中频率差不是 $f-\omega$，而是 $f+\omega\to2f$；因此不会出现与顺时针自然转频匹配的共振。这个比较需要考虑旋转符号，而不只比较正频率大小。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**21.4 解。** 对 $F_+=F_-=1$，有
$$
 W_+=\frac1{1+2\mathrm i}=\frac{1-2\mathrm i}5,\qquad W_-=1 .
$$
故 $|W_+|^2=1/5,\ |W_-|^2=1$，平均动能为 $(1/5+1)/2=3/5$，平均耗散为 $\gamma(1/5+1)=6/5$。平均驱动功率仅保留同旋转方向的系数乘积，交叉项为双频且平均为零：
$$
 \operatorname{Re}(F_+\bar W_+)+\operatorname{Re}(F_-\bar W_-)
 =1/5+1=6/5.
$$
这与平均耗散恰好相等，Coriolis 转向项未额外产生能量损失。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**21.5 解。** 当 $\gamma=0,f=\omega>0$ 且 $F=F_-e^{-\mathrm i ft}$ 时，乘积分因子后有 $(w e^{\mathrm i ft})'=F_-$，一般解为
$$
 w(t)=e^{-\mathrm i ft}(w(0)+F_-t).
$$
如果存在正周期 $T$，解应有界；但 $F_-\ne0$ 时 $|w(t)|\ge |F_-|t-|w(0)|$ 无界，矛盾。因此没有周期解。若驱动仅为 $F_+e^{\mathrm i ft}$，则
$$
 w_p(t)=\frac{F_+}{2\mathrm i f}e^{\mathrm i ft}
$$
是周期特解。任取常数 $C$，$w_p(t)+Ce^{-\mathrm i ft}$ 仍是解，且两项都以 $2\pi/f$ 为周期。因此没有阻尼时齐次转动不衰减，周期解一般不唯一，不同初值可以保留不同的自由旋转分量。

</div>

## 第二十二章

[返回第二十二章习题](22_rayleigh_damped_poincare_geostrophic_and_long_wave_roots.md#习题)

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**22.1 解。** 当 $f=0$，
$$
 p_{\gamma,K}(\lambda)=(\lambda+\gamma)(\lambda^2+\gamma\lambda+c^2K^2).
$$
纯横向速度对应 $\lambda=-\gamma$，另外两根是
$$
 \lambda=-\gamma/2\pm\sqrt{\gamma^2/4-c^2K^2}.
$$
当 $0<K<\gamma/(2c)$ 时，这两根不等且均为负实数；等于门槛时重根，仍无正弦振荡；大于门槛时才为含非零虚部的共轭根。恰在重根处，纵向振子一般包含 $t e^{-\gamma t/2}$ 项，不能当成两个独立的纯指数。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**22.2 解。** 归一化后，静止模态的动能占比为
$$
 \frac{|v|^2}{|e|^2+|v|^2}=\frac{c^2K^2}{f^2+c^2K^2}.
$$
对以 $e^{-i\omega t}$ 振荡的模态，$\omega=\pm\Omega$，质量式和横向动量式给 $u=\omega e/(cK)$、$v=-if u/\omega$。于是 $|u|^2+|v|^2=(\Omega^2+f^2)|e|^2/(c^2K^2)$。除以总平方范数后，占比为
$$
 \frac{\Omega^2+f^2}{c^2K^2+\Omega^2+f^2}
 =\frac{2f^2+c^2K^2}{2\Omega^2}.
$$
两种占比恰为 (22.5) 中相应实部一阶变化的负系数。能量按振幅平方变化，所以比较的是振幅衰减率，若写能量衰减率则另有二倍因子。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**22.3 解。** 设 $D(\gamma)=c^2\gamma/(\gamma^2+f^2)$。求导得
$$
 D'(\gamma)=c^2(f^2-\gamma^2)/(\gamma^2+f^2)^2.
$$
因此在 $\gamma<|f|$ 时递增，在 $\gamma>|f|$ 时递减；最大值 $c^2/(2|f|)$ 在 $\gamma=|f|$ 达到。$D$ 描述的是耦合水位和速度后，固定 $\gamma$ 再取长波的那个慢根，不是动量方程的直接速度衰减项。即便 $\gamma$ 越大，单独作用于速度的耗散越强，也不推出所有耦合波数的谱实部单调；本题已给出长波慢支领先系数的反方向变化。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**22.4 解。** 均匀态的散度与水位梯度都为零，所以 $\eta(t)=\eta(0)$。把平面向量识别成复数时 $J$ 乘以 $i$，于是 $w'(t)=-(\gamma+if)w(t)$，即 $w(t)=w(0)e^{-(\gamma+if)t}$。因为旋度仍为零，$Q(t)=-(f/H)\eta(0)$ 是常量，和 (22.3) 右端为零相符。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**22.5 解。** 先取弱阻尼，$\gamma$ 的一阶系数是 $-c^2K^2/(f^2+c^2K^2)$，随后展开为 $-(c^2/f^2)K^2+O(K^4)$。反过来先取长波，$K^2$ 的一阶系数是 $-c^2\gamma/(\gamma^2+f^2)$，随后展开为 $-(c^2/f^2)\gamma+O(\gamma^3)$。两种次序给出同一混合项 $-c^2\gamma K^2/f^2$，但单参数公式中的余项各自只在另一参数固定时成立；单凭二者不能写出统一余量。若需统一展开，可视三次式为 $\lambda,\gamma,K^2$ 的解析函数，从 $\partial_\lambda p_{0,0}(0)=f^2\ne0$ 另作二参数隐函数论证。

</div>

## 第二十三章

[返回第二十三章习题](23_rotating_tidal_potential_susceptibility_and_low_frequency_crossover.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**23.1 解。** 当 $f=0$，横向方程与其余两式解耦；因 $\gamma>0$，可以消去 (23.2) 分子分母公因子 $s+\gamma$，得到
$$
  \mathcal T_\gamma=\frac{c^2K^2}{s^2+\gamma s+c^2K^2}.
$$
这就是第七章单个水位模态的阻尼振子传递式，本征频率 $cK$、速度阻尼 $\gamma$。它在 $(\omega,\gamma)=(0,0)$ 的分母为 $c^2K^2>0$，故两个次序极限同为一，不再有不交换现象。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**23.2 解。** 在 $s=0$ 且 $K>0$，质量方程先给 $U_\parallel=0$，横向方程给 $\gamma U_\perp=0$，最后纵向方程给 $gE+\Phi_0=0$。当 $K=0$ 时，势梯度恰为零，从一开始就没有这个驱动；均匀水位由总水量守恒确定，而非由给势加了多少空间常数来确定。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**23.3 解。** 将 $\alpha=1/2,\nu=1$ 代入 (23.4) 得
$$
 \frac{(1-i)/2}{1/2-i}=\frac{3+i}{5},\qquad
 \left|\frac{3+i}{5}\right|=\frac{\sqrt{10}}5 .
$$
它有非零虚部，既不同于先令外势静止得到的 $1$，也不同于先令摩擦消失得到的 $1/2$。连振幅也确实与这两个值都不同。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**23.4 解。** 记 $q=c^2K^2$，在 $\omega=\Omega$ 时，(23.2) 分母展开为
$$
 -\gamma(2f^2+q)-i\Omega\gamma^2,
$$
而分子为 $q(\gamma-i\Omega)$。取模并约去分母的 $\gamma>0$，得
$$
 \gamma|\mathcal T_\gamma|
 =\frac{q\sqrt{\gamma^2+\Omega^2}}{\sqrt{(2f^2+q)^2+\Omega^2\gamma^2}}
 \longrightarrow \frac{q\Omega}{2f^2+q}>0.
$$
因此该频点的振幅按 $\gamma^{-1}$ 放大。这里 $\omega$ 固定为正，所以 $\omega/\gamma\to\infty$ 但 $\omega$ 本身不趋零，不能代入低频定理。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**23.5 解。** 用质量方程写 $U_\parallel=\omega E/(HK)$，用横向方程写 $U_\perp=-fU_\parallel/(\gamma-i\omega)$。再用 $E=-\mathcal T_\gamma\Phi_0/g$，结果是
$$
 |U_\parallel|^2+|U_\perp|^2
  =\frac{\omega^2|\Phi_0|^2}{H^2 K^2 g^2}
        |\mathcal T_\gamma|^2\left(1+\frac{f^2}{\gamma^2+\omega^2}\right).
$$
由 (23.5) 除去共同的量，并用 $c^2=gH$，得到
$$
 \frac{\operatorname{Im}\mathcal T_\gamma}{|\mathcal T_\gamma|^2}
 =\frac{\gamma\omega}{c^2K^2}
              \left(1+\frac{f^2}{\gamma^2+\omega^2}\right)>0.
$$
分母不为零：传递函数分子为 $c^2K^2(\gamma-i\omega)\ne0$，且分母不是谱根。

</div>

## 第二十四章

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

质量条件是 $[q-sh]=[h(u-s)]=0$，故令共同值为 $j$。动量条件是 $[h u(u-s)+gh^2/2]=0$。在括号中用 $u=s+v$ 展开，得到 $sj+hv^2+gh^2/2$；$sj$ 在两侧同值，故剩下 $[j^2/h+gh^2/2]=0$。若 $h_+\ne h_-$，
$$
             j^2\frac{h_+-h_-}{h_-h_+}
                    =\frac g2 (h_+^2-h_-^2),
$$
可约去非零差 $h_+-h_-$，即 $j^2=g h_-h_+(h_-+h_+)/2$。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

$h_+>h_-$，从 (24.4) 取 $j=\sqrt3>0$。相对速度为 $v_-=\sqrt3,v_+=\sqrt3/2$，实验室速度为 $u_-=\sqrt3-1/2,u_+=\sqrt3/2-1/2$。用相对速度除以各侧 $\sqrt{gh}$ 得 $\mathrm{Fr}_-=\sqrt3,\mathrm{Fr}_+=\sqrt3/(2\sqrt2)$。能量缺口为 $\sqrt3(2-1)^3/(4\cdot1\cdot2)=\sqrt3/8$，正号表明这道波前在机械能意义下可接受。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

只交换左右时，原来两处的 $h(u-s)$ 相等，故共同通量仍是同一个 $j$；但 $h_+-h_-$ 反号，$\mathcal D$ 也反号，原来的耗能间断变为增能间断。空间镜像则不只交换左右，$u,s$ 也都反号，因此 $j$ 与深度差同时反号。式 (24.4) 中它们各贡献一次变号，能量缺口保持不变；同一物理间断的可接受性不应取决于横坐标朝哪边。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

由 $\mathrm{Fr}_-^2=r(1+r)/2$，取正根
$$
                   r=\frac{\sqrt{1+8\mathrm{Fr}_-^2}-1}{2}.
$$
令 $r=1+\delta$，得 $\mathrm{Fr}_-^2=1+\tfrac32\delta+\tfrac12\delta^2$，所以 $\mathrm{Fr}_--1=\tfrac34\delta+O(\delta^2)$。把机械能通量缺口除以正质量通量 $j$，给每单位质量的能量损失 $g h_-\delta^3/[4(1+\delta)]$。若以水头长度计，再除以 $g$，首项为 $h_-\delta^3/4$。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

若强行要求 $s[u]=[u^2/2+gh]$，就有 $[u^2/2-su+gh]=0$，等价于 $[v^2/2+gh]=0$，差的常数只是 $-s^2/2$。但机械能通量缺口等于 $-j[v^2/2+gh]$，于是它必须为零；而满足动量跳跃条件且 $h_+\ne h_-$ 时，(24.3) 给 $j\ne0$，(24.4) 给缺口非零。这说明光滑解上的乘除与链式恒等式，不自动给出等价的间断弱形式。

</div>

## 第二十五章

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

稀疏支的导数为 $\sqrt{g/h}$，在 $h_K$ 的左极限为 $\sqrt{g/h_K}$。压缩侧写成 $(h-h_K)S(h)$，其中 $S(h)=\sqrt{g(1/h+1/h_K)/2}$ 在 $h_K$ 连续光滑，其右导数在接头处就是 $S(h_K)=\sqrt{g/h_K}$，因为乘在 $S'(h)$ 前的 $h-h_K$ 为零。两支在接头都取零，且一阶导数相同。因而换波型时方程不会出现一阶折角，但这不要求两支曲线在全部深度上相同。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

在 $h=2$，左边为 $2(\sqrt2-2)+\sqrt3/2<0$；在 $h=3$，左边为 $2(\sqrt3-2)+2\sqrt{2/3}>0$。例如首个不等式可用 $\sqrt2<3/2$、$\sqrt3/2<1$，第二个用 $\sqrt3>3/2$、$2\sqrt{2/3}>1$。由严格单调性有 $2<h_*<3$。第一支是稀疏波，第二支是压缩波。第一支扇头为 $u_L-c_L=-2$，扇尾为 $u_*-c_*=4-3\sqrt{h_*}<4-3\sqrt2<0$；整个扇形处在负的 $\xi$ 上。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

对 $a=0$ 初值无间断，$h_*=1,u_*=0$。对 $0<a<2$，两侧的 $f$ 相同，正根小于一，故用两个稀疏支。式 (25.4) 成为 $4(\sqrt h-1)+2a=0$，解得 $h_*=(1-a/2)^2$，代回任一速度式得 $u_*=0$。$a=2$ 时没有正深度中态，两扇的干边都在零速处相遇；$a>2$ 时左干边为 $2-a$、右干边为 $a-2$，中间有宽度 $(2a-4)t$ 的干区。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

$c_L=2,c_R=1$，左干边速度 $A_L=-4+4=0$，右干边速度 $A_R=3-2=1$。故 $0<x<t$ 是干区，宽度为 $t$（在所给无量纲坐标中）。若只改右速度，令 $u_R-2=A_L=0$，得 $u_R=2$；这时 $u_R-u_L=6=2(c_L+c_R)$，两扇恰在零深点相接。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

按新参数记波曲线为 $\widetilde f_K$。稀疏支中的平方根按 $\sqrt\lambda$ 变化；压缩支中的深度差乘 $\lambda$，根号中的逆深度除 $\lambda$，变化同样为 $\sqrt\lambda$。故 $\widetilde f_K(\lambda h)=\sqrt\lambda f_K(h)$，(25.4) 整体乘 $\sqrt\lambda$，有 $\widetilde h_*=\lambda h_*,\widetilde u_*=\sqrt\lambda u_*$（若中态存在）。干区条件中两侧也同乘 $\sqrt\lambda$，所以不改变波型；两条干边和扇边速度都乘 $\sqrt\lambda$。由 (24.2)，间断速度也乘 $\sqrt\lambda$，因为 $q$ 乘 $\lambda^{3/2}$、$h$ 乘 $\lambda$。新剖面为
$$
          \widetilde h(\xi)=\lambda h(\xi/\sqrt\lambda),
                \qquad \widetilde q(\xi)=\lambda^{3/2}q(\xi/\sqrt\lambda);
$$
湿区 $\widetilde u(\xi)=\sqrt\lambda u(\xi/\sqrt\lambda)$，干区无需指定 $u$。

</div>
