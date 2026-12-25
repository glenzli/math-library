# 第三十二章　导热材料没有共同周期，为什么调和平均仍然对

一根细棒的热阻密度有两道叠在一起的明暗纹，间距之比是无理数。沿棒找不到一段能平移拼满整根材料的基本胞，但从左端到右端测得的温差和热流仍可以用一个常数系数描述。原因不在于梯度把那些纹样抹平，而在于一维通量守恒：给定通量时，各个小段相加的是温降，也就是热阻密度的积分。下面把「长棒看见所有相位」写成对起点相位一致的误差；随后验算温度和通量会收敛，而梯度保留的振荡到底有多大。

## 1　把一维导热改写为热阻积分

在 $\mathbb T^m=\mathbb R^m/\mathbb Z^m$ 上用归一化 Haar 测度 $d\theta$。令 $b\in C(\mathbb T^m)$ 是热阻密度，$0<b_-\le b\le b_+<\infty$，记 $\beta=\int_{\mathbb T^m} b\,d\theta$。给定起点相位 $\vartheta$ 和频率向量 $\omega\in\mathbb R^m$，定义
$$
 b_{\varepsilon,\vartheta}(x)=b(\vartheta+\omega x/\varepsilon),\qquad
 a_{\varepsilon,\vartheta}(x)=b_{\varepsilon,\vartheta}(x)^{-1}.
$$
在 $0\le x\le1$ 解稳态方程
$$
 -(a_{\varepsilon,\vartheta}u_{\varepsilon,\vartheta}')'=f,\quad
 u_{\varepsilon,\vartheta}(0)=0,\quad u_{\varepsilon,\vartheta}(1)=D,\qquad f\in L^1(0,1).
 \tag{32.1}
$$
取 $F(x)=\int_0^x f(s)ds$，以下用 $a u'$ 表作带符号通量变量；实际 Fourier 热流是 $-a u'$。

**命题 32.1（常数通量偏移和热阻加权）。** 记 $b_\varepsilon=b_{\varepsilon,\vartheta}$，则唯一解为
$$
 q_\varepsilon=a_{\varepsilon,\vartheta}u_{\varepsilon,\vartheta}'=c_\varepsilon-F,\qquad
 c_\varepsilon=\frac{D+\int_0^1 b_\varepsilon F}{\int_0^1 b_\varepsilon},\qquad
 u_{\varepsilon,\vartheta}(x)=\int_0^x b_\varepsilon(s)[c_\varepsilon-F(s)]ds.
 \tag{32.2}
$$

**证明。** 分布意义下 $q_\varepsilon'=-f$，故 $q_\varepsilon=c_\varepsilon-F$。先乘 $b_\varepsilon$ 再积分给出温度，在 $x=1$ 用右边界固定常数，分母严格正。反过来 (32.2) 的导数有界，通量绝对连续，两端值和方程都满足。两个解相减只能有常通量；零温差则该常数乘正热阻积分为零，故唯一。$\square$

## 2　没有基本胞时，直接平均热阻

假定 $k\cdot\omega\ne0$ 对每个非零 $k\in\mathbb Z^m$。定义
$$
 P_{\varepsilon,\vartheta}(x)=\int_0^x[b_{\varepsilon,\vartheta}(y)-\beta]dy,\qquad
 \mathcal D_\varepsilon=\sup_{\vartheta\in\mathbb T^m,\ 0\le x\le1}|P_{\varepsilon,\vartheta}(x)|.
 \tag{32.3}
$$

**引理 32.2（起点一致的平均）。** $\mathcal D_\varepsilon\to0$；这个结论对任意连续环面函数、用其均值代替 $\beta$ 也成立。

**证明。** 对非零 Fourier 模 $e^{2\pi i k\cdot\theta}$，其积分是
$$
 e^{2\pi i k\cdot\vartheta}
 \frac{\varepsilon}{2\pi i\,k\cdot\omega}
 \bigl(e^{2\pi i (k\cdot\omega)x/\varepsilon}-1\bigr).
$$
固定 $k$ 时它由 $C_k\varepsilon$ 一致控制，常数模被均值取消。因此任意固定三角多项式结论成立。先在一致范数以三角多项式近似连续 $b$ 至误差 $\eta$，则积分差加上均值差最多 $2\eta$；再让 $\varepsilon$ 变小，最后让 $\eta\downarrow0$。没有使用有限周期，也没有声称 $C_k$ 在 $k$ 上一致。$\square$

**定理 32.3（温度和通量的定量归约）。** 有效系数为 $a_*=\beta^{-1}$。若 $u_*$ 以 $a_*$ 解同一边值问题，其通量为 $q_*=c_*-F$、$c_*=D/\beta+\int_0^1F$。有
$$
 \|u_{\varepsilon,\vartheta}-u_*\|_\infty+
 \|q_\varepsilon-q_*\|_\infty
 \le C(b_-,b_+)(|D|+\|f\|_1)\mathcal D_\varepsilon .
 \tag{32.4}
$$

**证明。** (32.2) 减去以 $b=\beta$ 所得的式子，
$$
 c_\varepsilon-c_*=
 \frac{\int_0^1 (b_\varepsilon-\beta)(F-c_*)}{\int_0^1 b_\varepsilon}.
$$
用 $P'=b_\varepsilon-\beta$ 分部积分，分子绝对值至多 $\mathcal D_\varepsilon(|F(1)-c_*|+\|f\|_1)$，分母至少 $b_-$；而 $|c_*|\le |D|/\beta+\|f\|_1$。温差误差分解为
$$
 (c_\varepsilon-c_*)\int_0^x b_\varepsilon+\int_0^x(b_\varepsilon-\beta)(c_*-F).
$$
第一项受前式控制，第二项在 $[0,x]$ 上同样分部积分。通量误差就是常数偏移之差，合并即可。$\square$

只有非共振就足以得到一致收敛；但当 $k\cdot\omega$ 可很接近零，控制傅里叶积分的常数可能大得不适合逐模累加。下一章单独处理速率。若有整数共振，环面空间均值不一定是轨道均值：例如 $\omega=(1,1)$ 时 $\theta_1-\theta_2$ 由起点决定，依赖这个差的热阻纹沿棒根本不振动。

## 3　温度梯度不是收敛到平滑面之后就消失

**推论 32.4（梯度微振荡与能量）。** 在定理假设下，一致于起点相位，
$$
 \begin{aligned}
 \lim_{\varepsilon\downarrow0}\int_0^1 |u_{\varepsilon,\vartheta}'-u_*'|^2dx
    &=\left(\int_{\mathbb T^m}(b-\beta)^2d\theta\right)
      \int_0^1(c_*-F)^2dx,\\
 \lim_{\varepsilon\downarrow0}\int_0^1 a_{\varepsilon,\vartheta}
       |u_{\varepsilon,\vartheta}'|^2dx
    &=\beta\int_0^1(c_*-F)^2dx .
 \end{aligned}
 \tag{32.5}
$$

**证明。** 梯度差分解为 $(b_\varepsilon-\beta)(c_*-F)+b_\varepsilon(c_\varepsilon-c_*)$。后者一致趋零，前者一致有界。对第一项的平方，取连续环面函数 $(b-\beta)^2$ 用引理 32.2，再把它的零平均原函数与绝对连续加权 $(c_*-F)^2$ 分部积分，误差趋零。能量等于 $\int b_\varepsilon(c_\varepsilon-F)^2$，先把 $c_\varepsilon$ 换成 $c_*$，再同样平均 $b$。$\square$

非平凡通量下，除非 $b$ 恒定，梯度一般不能在 $L^2$ 强收敛。微观温降在高热阻段更密，这一现象并不妨碍宏观解和总能量收敛。更一般的几乎周期均匀化见 [Kozlov 的原始工作](https://doi.org/10.1070/SM1979v035n04ABEH001561)，这里的一维证明不需引入高维正确子理论。

## 4　习题

<div data-mb-exercise="ch32-ex01">

**32.1　不用公周期也能直接积分。** 取 $\omega=(1,\sqrt2)$、$\vartheta=0$、$b(\theta)=2+\frac12\cos(2\pi\theta_1)+\frac14\sin(2\pi\theta_2)$，且 $f=0,D=1,\varepsilon=1/n$。算整根棒的热阻和通量，并说明为什么仅第一道纹正好积掉。

</div>

<div data-mb-exercise="ch32-ex02">

**32.2　有均匀热源时，零通量点会移动多少。** 取 $D=0,f=1$。说明 $q_\varepsilon$ 在何处为零，给出这个位置与 $1/2$ 的差的上界，要求只用 $b_-$ 和 $\mathcal D_\varepsilon$。

</div>

<div data-mb-exercise="ch32-ex03">

**32.3　通量可以精确不变，梯度仍振荡。** 取 $b(\theta)=\beta+\eta\cos(2\pi\theta_1)$、$|\eta|<\beta$、$\omega_1=1$、$\varepsilon=1/n$、$f=0$。对任意 $\vartheta$ 计算 $q_\varepsilon$、$\|u'_{\varepsilon,\vartheta}-u_*'\|_{L^2}^2$ 与总能量。

</div>

<div data-mb-exercise="ch32-ex04">

**32.4　整数共振记住了初始相位。** 改取 $\omega=(1,1)$，且 $b(\theta)=2+\eta\cos(2\pi(\theta_1-\theta_2))+\sigma\cos(2\pi\theta_1)$，$|\eta|+|\sigma|<2$。对 $f=0,D=1$ 求每个起点相位的极限通量；指出何时它不等于 $1/2$。

</div>

<div data-mb-exercise="ch32-ex05">

**32.5　直接用变分求常通量情形。** 对 $f=0$，在满足两端值的函数中证明最小能量 $\min \int_0^1 a_{\varepsilon,\vartheta}|v'|^2=D^2/\int_0^1 b_\varepsilon$，且写出等号时的导数。说明这也给出调和而不是算术平均。

</div>
