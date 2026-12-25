# 第四十三章　光绕黑洞一圈的速度，怎样写进准正常振荡的复频率

光子球告诉我们，一条光线在这里绕得有多快，以及轻轻偏离之后会逃得有多快。黑洞附近的波受到扰动，也会经历一段带有频率和衰减率的振荡；两种描述之间的联系，在短波极限里可以从势垒顶部的一条倒抛物线读出来。不过，势垒的顶部不是整个传播区：短波公式给出的领先尺度，不能自动变成任意角动量上的精确频率。本章先推导局部模型，再换成一个处处可解的势垒，验证同样两个尺度能怎样出现在精确共振里。

## 43.1　势顶附近的平方根尺度

沿用 $L=\ell+1/2$、$h=L^{-1}$，将 (42.1) 写成
$$
 -h^2 u_{xx}+(U+h^2W)u=(\omega/L)^2 u .
$$
令 $x=x_c+\sqrt h\,y$、$(\omega/L)^2=U(x_c)+h z$。对固定的 $y$ 区间，$\partial_x=h^{-1/2}\partial_y$，而 $U-U(x_c)=h U_{xx}(x_c)y^2/2+O(h^{3/2})$。所以除以 $h$ 后得到模型
$$
  -v_{yy}-a^2y^2v=zv,\qquad a=\sqrt{-U_{xx}(x_c)/2}>0 .
 \tag{43.1}
$$
这是局部的倒谐振子。在远离其顶点的两端，对应朝两边流出的相位为 $e^{ia y^2/2}$：其空间相位导数 $ay$ 在左边为负，在右边为正。在这个解析模型内旋转 $y=e^{i\pi/4}s$，这条相位支变为衰减的 $e^{-a s^2/2}$，相反相位变为增长支。旋转后的算子为
$$
 -i\bigl(-\partial_s^2+a^2s^2\bigr).
$$
因此相应的离散模型频率参数为 $z_n=-i(2n+1)a$，$n=0,1,\ldots$，由通常的 Hermite 谐振子给出。固定 $n$，取 $\omega$ 的正实部支，将这个局部值代入平方频率并展开平方根，得到领先的势顶近似
$$
 \omega_{\ell n}\ \simeq\ L\Omega_c-i(n+\tfrac12)\lambda_c,\qquad
 \Omega_c=\sqrt{U(x_c)},\quad \lambda_c=a/\Omega_c .
 \tag{43.2}
$$
实部读圆光线的角频率，虚部读径向不稳定率。这里固定径向序号 $n$ 并令 $L$ 很大；在全 Schwarzschild 问题中将它证明为真实共振的渐近，还需将局部解与两端的传播支匹配。[Cardoso 等人](https://doi.org/10.1103/PhysRevD.79.064016)给出了几何光学相应的短波分析；不能只从 Taylor 二次项断言有限 $\ell$ 的谱，也不能从这一公式独自判断任意晚时间的信号尾部。

## 43.2　一个可以全程解完的双曲势垒

改取
$$
       -u_{xx}+V_{\rm p}\operatorname{sech}^2(\alpha x)u=\omega^2 u,
       \qquad \alpha>0,\quad V_{\rm p}>\alpha^2/4 .
 \tag{43.3}
$$
这是正的 Pöschl–Teller 势垒，注意不是负的势阱。两端仍以 $e^{-i\omega t}$ 为时间约定，左端只允许 $e^{-i\omega x}$，右端只允许 $e^{i\omega x}$ 的解析传播支。这类替代势垒曾被用于黑洞衰荡近似，背景见 [Ferrari 与 Mashhoon](https://doi.org/10.1103/PhysRevD.30.295)。

**定理 43.1（双曲势垒的非零实部共振支）。** (43.3) 在 $\Re\omega\ne0$ 处的准正常模频率恰为
$$
       \omega_{n,\pm}
         =\pm\sqrt{V_{\rm p}-\alpha^2/4}
                       -i\alpha(n+\tfrac12),\qquad n=0,1,\ldots .
 \tag{43.4}
$$

**证明。** 令 $\eta=(1+\tanh(\alpha x))/2\in(0,1)$，$q=\omega/\alpha$。因为 $\eta'=2\alpha\eta(1-\eta)$、$\operatorname{sech}^2(\alpha x)=4\eta(1-\eta)$，原方程变为
$$
 \eta(1-\eta)u_{\eta\eta}+(1-2\eta)u_\eta+
 \left[\frac{q^2}{4\eta(1-\eta)}-\frac{V_{\rm p}}{\alpha^2}\right]u=0 .
$$
置 $u=[\eta(1-\eta)]^{-i q/2}F(\eta)$，两端的指数奇项被消去；其余的方程为
$$
 \eta(1-\eta)F''+[c-(a_++a_-+1)\eta]F'-a_+a_-F=0,\qquad
 c=1-iq,\quad a_\pm=\tfrac12-iq\pm i\beta,\quad
 \beta=\sqrt{V_{\rm p}/\alpha^2-1/4}.
$$
当 $\Re\omega\ne0$ 时，端点的两个幂指数之差非整数。左端 $\eta\sim e^{2\alpha x}$，选择在 $\eta=0$ 解析且值为一的 Gauss 函数 $F(\eta)= {}_2F_1(a_+,a_-;c;\eta)$，即得到左出射支。利用 [Gauss 超几何连接式](https://dlmf.nist.gov/15.10#E21) 延拓至右端：两项的 $F$ 指数为 $0$ 和 $c-a_+-a_-=iq$。在 $1-\eta\sim e^{-2\alpha x}$ 的右侧，后者乘上公共前因子后是入射 $e^{-i\omega x}$，其系数为
$$
 \frac{\Gamma(c)\Gamma(a_++a_--c)}{\Gamma(a_+)\Gamma(a_-)} .
$$
$\Re\omega\ne0$ 时分子的两个 Gamma 函数均非零且无极点，故入射系数为零恰要求 $a_+=-n$ 或 $a_-=-n$，也就是分母有极点。解这两式，即得 (43.4)。$\square$

## 43.3　同样的顶部，不必有同样的高阶频率

双曲势垒在 $x=0$ 的曲率为 $-2\alpha^2 V_{\rm p}$。若要匹配上一章的大 $L$ 势顶首项，可以将其平移到 $x_c$，取
$$
         V_{\rm p}=L^2 U(x_c),\qquad
         \alpha=\sqrt{-U_{xx}(x_c)/(2U(x_c))}=\lambda_c .
$$
此时 (43.4) 的正实部支给
$$
 \omega_{n,+}= L\Omega_c-i\lambda_c(n+\tfrac12)
              -\frac{\lambda_c^2}{8L\Omega_c}+O(L^{-3})
$$
（这是**替代势垒**自己的展开）。前两项与 (43.2) 相同。可是两模型的远区尾不同，Schwarzschild 势还含有 $W$、顶点位移及三次、四次项；这个精确替代模型的 $L^{-1}$ 修正并非原黑洞的精确修正。可解模型的价值是检查共振条件、符号和领头尺度，而不是省去这些差异。

## 习题

<div data-mb-exercise="ch43-ex01">

**43.1　最低的双曲势垒模可以不解超几何。** 将 $u(x)=(\operatorname{sech}\alpha x)^{-i\omega/\alpha}$ 直接代入 (43.3)，求允许的 $\omega$，再检查其两端的传播支。

</div>

<div data-mb-exercise="ch43-ex02">

**43.2　超几何的第二项为何是右入射。** 在 $\eta\uparrow1$，比较 $F$ 的两个幂指数乘上公共前因子后的 $x$ 指数。若选择分子 Gamma 有极点的纯虚频率，为什么不能直接套定理 43.1 的零点论证？

</div>

<div data-mb-exercise="ch43-ex03">

**43.3　用一条已知的峰和曲率估计双曲势垒。** 以 Schwarzschild 的 $U(x_c)=1/(27M^2)$ 和 $U_{xx}(x_c)=-2/(729M^4)$ 匹配 (43.3)，求 $\alpha$ 及 $\omega_{n,+}$ 的实、虚部。说明哪一部分是替代模型精确的，哪一部分可用来对照原势的短波形式。

</div>

<div data-mb-exercise="ch43-ex04">

**43.4　为什么衰减号是负的。** 在 (43.1) 做同一个复旋转，推导 $z_n$。解释若误用 $e^{-ia y^2/2}$ 作为向外传播支，为什么会得到与时间约定不相容的增长号。

</div>

<div data-mb-exercise="ch43-ex05">

**43.5　开系统的模态并不是可积的驻波。** 用 (43.4) 的虚部判断纯出射径向函数在 $\pm\infty$ 的模长阶数。再用共轭和时间频率变号说明为什么实势的两组频率 $\omega_{n,+},\omega_{n,-}$ 成对出现。

</div>

[查看习题解答](SOLUTIONS.md#第四十三章)
