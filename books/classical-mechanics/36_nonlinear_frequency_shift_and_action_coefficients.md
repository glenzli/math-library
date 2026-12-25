# 第三十六章　小振幅振子的频率怎样从势能的高阶项里冒出来

第 7 章把光滑势的最低点附近近似为线性弹簧，得到小振幅频率 $\omega$。如果再增加一些振幅，势的三次和四次项可能共同改变频率。在对称性不好的势阱里，三次项也许首先引起左右转折位置的变化，却不在最低阶直接给出周期变化。怎样在严格的积分公式中区分这些作用？上一章的带符号的能量坐标让这个计算简化为一个普通的 Taylor 展开。

## 36.1　把会变动的积分端点变成固定区间

取第 35 章的单势阱，额外假设 $V$ 在零点附近实解析且 $V''(0)=\kappa>0$，记 $\omega=\sqrt{\kappa/m}$、$s(x)=\operatorname{sgn}(x)\sqrt{2V(x)/\kappa}$。因 $V(x)=\kappa x^2/2+O(x^3)$，$s(x)$ 在零点可解析延拓为 $x$ 乘以一个正的、在零点等于 $1$ 的解析平方根。因此其逆函数 $X(s)$ 也在零附近实解析，且 $X(0)=0,X'(0)=1$。

对充分小的正能量 $E$，令 $\mathfrak a=\sqrt{2E/\kappa}$；这是按能量定义的振幅，未必等于物理空间中某个转折点位置。由转折点积分改用 $s$，
$$
 T(E)=\frac{2}{\omega}\int_{-\mathfrak a}^{\mathfrak a}
      \frac{X'(s)}{\sqrt{\mathfrak a^2-s^2}}\,ds
 =\frac{2}{\omega}\int_{-\pi/2}^{\pi/2}
      X'(\mathfrak a\sin\theta)\,d\theta.
 \tag{36.1}
$$
第一式的系数来自 $\sqrt{2m}/\sqrt{\kappa/2}=2/\omega$，第二式换元消去转折点的平方根奇性。这样积分区间不再随振幅改变，可以在解析函数 $X'$ 内直接展开并逐项积分。

**命题 36.1（只看逆坐标的奇数阶系数）。** 若 $X(s)=\sum_{k\ge1}c_k s^k$（$c_1=1$），在充分小的能量范围内，
$$
 \frac{T(E)}{2\pi/\omega}=
 \sum_{j\ge0}(2j+1)c_{2j+1}\frac{\binom{2j}{j}}{4^j}
                     \mathfrak a^{2j}.
 \tag{36.2}
$$
故周期在 $E=0$ 附近解析，等时性当且仅当 $c_{2j+1}=0$ 对所有 $j\ge1$ 成立。

**证明。** 把 $X'$ 的收敛幂级数代入 (36.1)，选 $\mathfrak a$ 小于收敛半径使其在积分区间上一致收敛，允许逐项积分。对于奇次 $\sin^{2j+1}\theta$，积分因奇性为零；偶次积分由 Beta 公式得
$$
 \frac1\pi\int_{-\pi/2}^{\pi/2}\sin^{2j}\theta\,d\theta
 =\frac{\binom{2j}{j}}{4^j}.
$$
于是周期的幂级数就是 (36.2)，它只含 $\mathfrak a^2=2E/\kappa$ 的整数次幂。所有偶次积分因子及 $(2j+1)$ 都非零，所以周期级数只有常数项时且仅当所有相应 $c_{2j+1}$ 为零。证毕。

这与定理 35.3 一致：逆坐标中的偶函数剪切只改变势阱左右位置的共同偏移，从而不直接改动周期。需要注意的是，原势能的奇数阶项与逆坐标的偶数阶项不是完全同义；反函数的计算会把原势的几种非线性系数混合起来。

## 36.2　三次项与四次项的共同影响

设最低点附近的力学势写为
$$
 V(x)=\frac\kappa2 x^2+\frac{\alpha}{3}x^3+\frac{\beta}{4}x^4+O(x^5),
 \tag{36.3}
$$
其中 $\alpha,\beta$ 为实常数，$\beta$ 的符号不影响足够小能量处的局部稳定最低点。它们也分别给力 $-V'(x)$ 中的二次与三次非线性。

**定理 36.2（首个能量频移系数）。** 对 (36.3)，能量振幅 $\mathfrak a=\sqrt{2E/\kappa}\to0$ 时，
$$
 \begin{aligned}
 T(E)&=\frac{2\pi}{\omega}\,[1+D\mathfrak a^2+O(\mathfrak a^4)],\\
 \Omega(E)&=\frac{2\pi}{T(E)}
       =\omega[1-D\mathfrak a^2+O(\mathfrak a^4)],\\
 D&=\frac{5\alpha^2}{12\kappa^2}-\frac{3\beta}{8\kappa}.
 \end{aligned}
 \tag{36.4}
$$

**证明。** 对带符号的能量坐标的解析表达式展开平方根：
$$
 \begin{aligned}
 s(x)
 &=x\sqrt{1+\frac{2\alpha}{3\kappa}x+
                    \frac{\beta}{2\kappa}x^2+O(x^3)}\\
 &=x+p x^2+q x^3+O(x^4),\\
 p&=\frac{\alpha}{3\kappa},\qquad
 q=\frac{\beta}{4\kappa}-\frac{\alpha^2}{18\kappa^2}.
 \end{aligned}
$$
令 $x=X(s)=s+a_2 s^2+a_3s^3+O(s^4)$ 代回 $s(x)$，比较二次项得 $a_2=-p$，三次项得 $a_3=2p^2-q$。因此
$$
 a_3=\frac{5\alpha^2}{18\kappa^2}-\frac{\beta}{4\kappa}.
$$
由命题 36.1，周期的 $\mathfrak a^2$ 系数是 $3a_3/2=D$，奇次振幅项精确消失，所以余项是 $O(\mathfrak a^4)$。取周期倒数即得到频率公式。证毕。

例如对称的四次硬化势 $\alpha=0,\beta>0$，最低阶周期缩短，实际频率随能量增加；若 $\beta=0,\alpha\ne0$，虽然原非线性是奇三次势，频移却只与 $\alpha^2$ 有关，且最低阶频率降低。两种非线性的作用可以抵消：$D=0$ 当且仅当 $\beta=10\alpha^2/(9\kappa)$。这仅说明到能量一阶为止没有非线性频移，不说明所有振幅的周期都相等。

**例 36.3（首阶抵消不等于精确等时）。** 取逆坐标 $X(s)=s+\epsilon s^5$，$\epsilon\ne0$，限制足够小的对称区间以保证 $X'(s)>0$。从 $V(x)=\kappa[X^{-1}(x)]^2/2$ 构造的势在四次阶以前与谐振子相同，故 $D=0$。但由 (36.2) 精确得到
$$
 T(E)=\frac{2\pi}{\omega}\left(1+\frac{15}{8}\epsilon\,\mathfrak a^4\right).
$$
它在非零 $\epsilon$ 时并非恒定。对比上一章的偶函数剪切：在那里所有更高奇数阶逆系数都为零，因此才真正实现等时性。

## 36.3　作用量中的二次项就是频率关于作用量的首阶变化

作用量 $I=(2\pi)^{-1}\oint p\,dx$ 将周期与 Hamilton 量联系起来。根据前章的能量积分，对于足够小正能量，
$$
 I(E)=\frac{\sqrt{2m}}{\pi}\int_{x_-(E)}^{x_+(E)}
                     \sqrt{E-V(x)}\,dx .
$$
利用同前章的 $v$ 变量、再用 $\sqrt{E-v}=\tfrac12\int_v^E (z-v)^{-1/2}\,dz$ 和 Tonelli 定理，得到
$$
 I(E)=\frac1{2\pi}\int_0^E T(z)\,dz.
 \tag{36.5}
$$
因此 $dI/dE=T(E)/(2\pi)>0$，且 $I(0)=0$。这避免了直接微分随能量移动的积分端点而漏掉奇性的风险。

**推论 36.4（能量作为作用量的函数）。** 在 (36.3) 的局部模型中，
$$
 I(E)=\omega^{-1}\left(E+\frac{D}{\kappa}E^2+O(E^3)\right),
 \qquad
 E(I)=\omega I-\frac Dm I^2+O(I^3).
 \tag{36.6}
$$
因而以作用量为变量的角频率满足
$$
 \frac{dE}{dI}=\omega-\frac{2D}{m}I+O(I^2)
 =\Omega(E(I)).
 \tag{36.7}
$$

**证明。** 将 $\mathfrak a^2=2E/\kappa$ 代入 (36.4)，对 (36.5) 积分，得第一式。由于 $I'(0)=1/\omega\ne0$，存在解析逆函数。取 $E=\omega I+B I^2+O(I^3)$ 比较系数，得到 $B=-D\omega^2/\kappa=-D/m$。解析性保证可逐项求导，且逆函数定理给 $dE/dI=2\pi/T(E)$。证毕。

在这个一自由度系统中，作用量角坐标下的 Hamilton 量就是 $E(I)$，二次系数 $-D/m$ 正是最低阶的非线性作用量修正。若 $D$ 非零，邻近但不同的作用量具有不同频率；若 $D=0$，需查看更高阶系数，不能直接声称不同作用量的运动频率永远一样。等时势的特殊情况对应 $E(I)=\omega I$ 精确成立。

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　纯四次修正。** 设 $V(x)=\kappa x^2/2+\beta x^4/4$，$\beta\ne0$。用 (36.4) 写出能量振幅下的周期与频率的首阶修正，并将其用能量 $E$ 表示。判断 $\beta>0$ 与 $\beta<0$ 两种小振幅情况。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　完全抵消需要怎样的四次系数。** 若三次势系数 $\alpha\ne0$，求使首阶 $D=0$ 的 $\beta$。对上一章的局部剪切 $X(s)=s+c s^2$，反演 $s(x)$ 到三次阶并求由此得到的 $\alpha,\beta$，核对是否恰满足这个关系。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　第六次势的修正。** 取 $V(x)=\kappa x^2/2+\gamma x^6/6$，$\gamma\ne0$。展开逆坐标至五次阶，求首个非零的周期修正。说明为什么此例的周期不含 $\mathfrak a^2$ 项。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　更高阶一个奇系数也能破坏等时性。** 取整数 $j\ge1$、$c\ne0$，在足够小的区间令 $X(s)=s+c s^{2j+1}$。求其周期的精确局部表达式，并比较 $X(s)=s+c s^{2j}$ 的情况。两种情形的势均由 $V(X(s))=\kappa s^2/2$ 定义。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　从作用量而不是振幅描述硬化。** 对 $\alpha=0,\beta>0$ 的势 (36.3)，求 (36.6) 中的二次作用量系数，并验证 $\Omega(E(I))$ 与作用量导数 (36.7) 一致。再取本章的等时势条件，说明 $E(I)$ 是否还会有更高阶项。

</div>

[查看习题解答](SOLUTIONS.md#第三十六章)
