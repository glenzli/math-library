# 第四十九章　环面不再要求振型绕一圈后相位原样返回，谱行列式会变成怎样的乘积

第二十一章改变平直环面的绕行相位，使其 Fourier 格整体平移；第四十七章则用未平移的格推导了谱行列式的 eta 乘积。这两个结构可以合在一起：把格点移到非整数位置后，零模通常消失，行列式不再具有原来的尺度因子，而是变成一个取决于两条绕行相位的指数乘积。这里将逐项证明其特殊值，尤其说明当某一个格坐标的相位恰为整数时，为何不能把相应的零频带简单略去。

## 49.1 平移格上的正谱

设 $\tau=x+iy$，$y>0$，取 $T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$，面积为 $y$。取相位参数 $(a,b)\in\mathbb R^2/\mathbb Z^2$。可在覆盖平面上采用准周期函数来描述平坦复线丛截面，它在加周期 $1,\tau$ 时分别乘 $e^{2\pi ia},e^{2\pi ib}$。其 Fourier 频率的两格坐标是 $m+a,n+b$（$m,n\in\mathbb Z$）。由第 21 章的联络谱与准周期 Fourier 展开，非负 Laplace 本征值为

$$
 \lambda_{mn}(a,b)=\left(\frac{2\pi}{y}\right)^2
 \left[(n+b-(m+a)x)^2+(m+a)^2y^2\right].
 \tag{49.1}
$$

若 $(a,b)\notin\mathbb Z^2$，则每个本征值严格正，此时无需移除零模。定义

$$
 Z_{a,b}(s)=\left(\frac y{2\pi}\right)^{2s}
 \sum_{m,n\in\mathbb Z}
  \left[(n+b-(m+a)x)^2+(m+a)^2y^2\right]^{-s}.
 \tag{49.2}
$$

在 $\operatorname{Re}s>1$ 绝对收敛。我们将证明它延拓到零点且满足 $Z_{a,b}(0)=0$，并计算 $\det\Delta_{a,b}=\exp[-Z_{a,b}'(0)]$。平移参数以整数改变时只是 Fourier 指标重新编号；两参数共同变号也不改谱。但单独变号一般不是斜格上的对称变换。

## 49.2 当第一条相位不平凡时，先对第二个格坐标求和

将 $a$ 化在 $0<a<1$，从而 $m+a$ 始终不为零。记 $v_m=m+a$、$c_m=b-v_mx$。对每个 $m$，用 Gamma 积分与一维 Poisson 公式

$$
 \sum_{n\in\mathbb Z}e^{-t(n+c_m)^2}
   =\sqrt{\pi/t}\sum_{k\in\mathbb Z}e^{-\pi^2k^2/t}e^{2\pi i k c_m}.
$$

初始半平面中平方和与积分的交换有绝对收敛保证。将其中 $k=0$ 的部分分出得到

$$
 Z^{(0)}(s)=
    \left(\frac y{2\pi}\right)^{2s}
    \frac{\sqrt\pi\,\Gamma(s-1/2)}{\Gamma(s)}y^{1-2s}
       \bigl[\zeta_H(2s-1,a)+\zeta_H(2s-1,1-a)\bigr],
 \tag{49.3}
$$

其中 Hurwitz ζ 定义为 $\zeta_H(z,a)=\sum_{j\ge0}(j+a)^{-z}$（$\operatorname{Re}z>1$ 后延拓），因为 $|m+a|$ 的正、负两支正好是 $j+a,j+1-a$。其余部分是

$$
 \begin{aligned}
 Z^{(1)}(s)=&\left(\frac y{2\pi}\right)^{2s}\frac{\sqrt\pi}{\Gamma(s)}
 \sum_{m\in\mathbb Z,\,k\ne0}e^{2\pi i k c_m}\\
 &{}\cdot\int_0^\infty t^{s-3/2}
     e^{-(v_my)^2t-\pi^2k^2/t}dt .
 \end{aligned}
 \tag{49.4}
$$

这里需要确认无零频带时分解的余项仍可延拓。记 $\delta=\min(a,1-a)>0$，则 $|v_m|\ge\delta$，对所有 $m\in\mathbb Z,k\ne0$ 有

$$
 e^{-(v_my)^2t-\pi^2k^2/t}
 \le e^{-\pi |v_m|y|k|}
       e^{-\delta^2y^2t/2-\pi^2/(2t)} .
$$

第一因子对 $m\in\mathbb Z,k\ne0$ 可求和：对固定 $m$ 是以 $e^{-\pi |v_m|y}$ 为比的几何级数，且分母统一大于等于 $1-e^{-\pi\delta y}>0$，然后对 $m$ 求和有限。后面的积分因子在零和无穷有指数支配；对 $s$ 的任意紧集及有限阶导数（增添 $\log t$ 因子）亦然。故去掉 $1/\Gamma(s)$ 后的积分和为 $s$ 的整函数，显式因子也在零点全纯。因此 (49.3)–(49.4) 给出原谱 ζ 的延拓，且两项均包含 $1/\Gamma(s)$ 的零点，故 $Z_{a,b}(0)=0$。

## 49.3 从 Hurwitz 特殊值与指数积分得到乘积

采用 Hurwitz ζ 的经典特殊值 $\zeta_H(-1,a)=-B_2(a)/2$，其中二次 Bernoulli 多项式为

$$
 B_2(a)=a^2-a+\tfrac16.
$$

这一特殊值也可直接从 Euler–Maclaurin 公式得到：在 $\zeta_H(z,a)$ 截断到 $N$ 项后的积分尾首三个项是 $(N+a)^{1-z}/(z-1)$、$(N+a)^{-z}/2$ 和 $z(N+a)^{-z-1}/12$。进一步项及带四阶导数的余项在 $z=-1$ 含因子 $z(z+1)$ 且余项积分在那里收敛，所以为零。故在该点，

$$
 \zeta_H(-1,a)=
  \sum_{j=0}^{N-1}(j+a)-\tfrac12(N+a)^2+
       \tfrac12(N+a)-\tfrac1{12}
 =-\tfrac12(a^2-a+1/6).
$$

又 $B_2(1-a)=B_2(a)$。由 $\Gamma(-1/2)=-2\sqrt\pi$、$1/\Gamma(s)=s+O(s^2)$，式 (49.3) 的零点导数

$$
 (Z^{(0)})'(0)=2\pi y B_2(a).
 \tag{49.5}
$$

余项采用第四十七章得到的指数积分 (47.6)，

$$
 (Z^{(1)})'(0)=
 \sum_{m\in\mathbb Z}\sum_{k\ne0}
 \frac{e^{-2\pi|v_m|y|k|}e^{2\pi i k c_m}}{|k|}
 =-2\sum_{m\in\mathbb Z}\log|1-e^{-2\pi |v_m|y+2\pi i c_m}|.
 \tag{49.6}
$$

第二等式将 $k$ 的正负两支合并，利用 $\operatorname{Re}\log(1-z)=-\sum_{k\ge1}\operatorname{Re}(z^k)/k$（$|z|<1$）。

**定理 49.1（非平凡平坦相位的二维谱行列式）。** 对 $0<a<1$，

$$
 \boxed{\det\Delta_{a,b}=e^{-2\pi y B_2(a)}
     \prod_{m\in\mathbb Z}
       |1-\exp(-2\pi |m+a|y+2\pi i(b-(m+a)x))|^2 .}
 \tag{49.7}
$$

所有因子都为正，乘积非零且对数级数绝对收敛。对于固定 $y>0$ 及 $0\le a\le1$，去掉有限个靠近原点的项后，尾收敛甚至与 $a,b$ 一致。

**证明。** 公式由 (49.5)–(49.6) 求和取负再取指数即得。对尾部 $|m|\ge2$，有 $|m+a|\ge |m|-1$，令 $\rho=e^{-2\pi y}<1$。则因子中指数模不超过 $\rho^{|m|-1}$，并用第四十七章的对数界，任意 $M\ge1$ 有

$$
 \sum_{|m|>M}\left|\log|1-e^{-2\pi |m+a|y+2\pi i c_m}|^2\right|
 \le \frac{4\rho^M}{(1-\rho)(1-\rho^M)}.
 \tag{49.8}
$$

所以无穷乘积收敛且正；在 $0<a<1$ 时所有有限项也严格非零。证毕。

由于 $Z_{a,b}(0)=0$，把环面整体线性缩放 $r>0$（相位沿两周期保持）时，$Z_{a,b}(s)$ 只乘 $r^{2s}$，故零点导数不变，行列式与尺度无关。这和无相位时扣除零模的行列式乘 $r^2$ 有根本区别；不是简单地沿用第四十七章的面积因子。

## 49.4 第一条相位为零时的单独频带

若 $a=0$、$b\notin\mathbb Z$，把 $b$ 化到 $(0,1)$。此时 $m=0$ 的谱值为 $(2\pi/y)^2(n+b)^2$，仍然严格正；不能采用上节 $m+a\ne0$ 的积分展开。其单独 ζ 函数为

$$
 Z_\text{band}(s)=(y/2\pi)^{2s}
       [\zeta_H(2s,b)+\zeta_H(2s,1-b)] .
$$

此处用经典一维 Hurwitz 特殊值 $\zeta_H(0,b)=1/2-b$、$\zeta_H'(0,b)=\log\Gamma(b)-\frac12\log(2\pi)$。前者在两支相加后为零，求导并由 Gamma 反射公式 $\Gamma(b)\Gamma(1-b)=\pi/\sin(\pi b)$ 得

$$
 Z_\text{band}'(0)=-2\log(2\sin(\pi b)),\quad
 \exp[-Z_\text{band}'(0)]=4\sin^2(\pi b).
$$

对 $m\ne0$ 的剩余带采取与第四十七章相同的 Poisson 求和，只是相位 $c_m=b-mx$ 替代 $-mx$。$k=0$ 部分为该章 (47.2)，导数 $\pi y/3=2\pi y B_2(0)$；非零 $k$ 部分同 (49.6) 只排除 $m=0$。所以 (49.7) 也在 $a=0,b\notin\mathbb Z$ 成立，其中 $m=0$ 因子恰为 $|1-e^{2\pi ib}|^2=4\sin^2(\pi b)$，即唯一需要另算的频带。同样 $Z_{0,b}(0)=0$。在全平凡相位 $(0,0)$，该因子变为零；原谱出现真正零模，应另定义扣除零模的行列式，不能把其值误认成 (49.7) 的连续值。

## 49.5 二维小相位时如何取回去零模行列式

取 $a\downarrow0$、$b\to0$（$0\le a<1$）。此时 $\lambda_{00}(a,b)$ 是唯一趋零的谱值。其余 $m,n$ 的格点离开原点有一致正下界；这是因为对偶格离散且平移很小。由 (49.1) 得

$$
 \lambda_{00}(a,b)=\frac{4\pi^2}{y^2}|b-a\tau|^2.
$$

在 (49.7) 中，$m=0$ 因子为
$|1-\exp(-2\pi ay+2\pi i(b-ax))|^2$。因 $1-e^z=-z+O(|z|^2)$，只要 $(a,b)\ne(0,0)$ 且趋近零，此因子与 $\lambda_{00}$ 的比值趋于 $y^2$。其余乘积因由 (49.8) 一致控制尾，故可将极限移入，得到

$$
 \lim_{(a,b)\to(0,0)}
 \frac{\det\Delta_{a,b}}{\lambda_{00}(a,b)}
 =y^2 e^{-\pi y/3}\prod_{m\ge1}|1-e^{2\pi i m\tau}|^4
 =\det{}'\Delta_{T_\tau}.
 \tag{49.9}
$$

此处写从 $a\ge0$ 逼近足够，因为共同变号 $(a,b)\mapsto(-a,-b)$ 不改谱亦不改 $\lambda_{00}$；它将另一侧逼近变成已处理的一侧。同样当 $a=0,b\ne0$ 时上一节的频带公式成立。这个极限说明平凡相位时需要删除零模并不是乘积公式的缺陷，而是零模显式消失导致的精确一次因子。下一章将不使用二维乘积，直接在任意维平直环面上证明相同结构。

## 习题

<div data-mb-exercise="ch49-ex01">

**练习 49.1。** 取 $\tau=2i$、$a=1/2,b=0$。写出 (49.7) 的实正因子式，把正负的 $m+a$ 合并，并给出最低本征值及重数。

</div>

<div data-mb-exercise="ch49-ex02">

**练习 49.2。** 求 $B_2(1/3),B_2(2/3),B_2(1/2)$，并写出 $y=3$ 时 (49.7) 对应指数前因子。

</div>

<div data-mb-exercise="ch49-ex03">

**练习 49.3。** 在 $a=0,b=1/2$ 时，计算 $m=0$ 频带的行列式；改将环面按比例 $r>0$ 缩放，说明这一带单独的 ζ 行列式是否变化。

</div>

<div data-mb-exercise="ch49-ex04">

**练习 49.4。** 对矩形环面 $\tau=iy$，固定 $0<a<1$ 不动。用乘积公式证明行列式关于 $b\in[0,1/2]$ 严格递增。

</div>

<div data-mb-exercise="ch49-ex05">

**练习 49.5。** 令 $a=0,b\to0$ 且 $b\ne0$。直接用 (49.7) 将行列式除以 $4\pi^2b^2/y^2$ 计算极限，并解释为什么这种除法与原行列式整体缩放不变并不矛盾。

</div>

[查看本章题解](SOLUTIONS.md#第四十九章)
