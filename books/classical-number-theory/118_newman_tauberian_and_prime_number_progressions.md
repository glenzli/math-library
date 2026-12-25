# 第一百一十八章　从开邻域的解析性回到素数计数：Newman 的 Tauberian 引理

即使知道一个 Dirichlet 级数在一处恰有一阶极点，也还不能随意把极点留数当成计数函数的线性主项。我们现在已经把带素数幂权重的级数控制到了整条边界线上，而第八章又给出它的初等线性上界。将这两类信息结合的一个简洁方法是 Newman 的 Tauberian 引理：通过有限 Laplace 积分、复积分路径以及一个在圆端点消去奇异界的因子，先得到反常积分收敛，再凭计数函数的单调性得到点态渐近。

## 118.1 有界函数的 Laplace 积分：允许路径进入左侧一点点

**定理 118.1（Newman 的 Tauberian 引理）。** 设 $f:[0,\infty)\to\mathbb C$ 局部可积，且 $|f(t)|\le M$。其 Laplace 变换
$$
 F(z)=\int_0^\infty f(t)e^{-zt}\,\mathrm dt\qquad(\operatorname{Re}z>0)
$$
若可全纯延拓至包含闭右半平面的一个开集，则反常积分 $\int_0^\infty f(t)\,\mathrm dt$ 收敛，且等于延拓值 $F(0)$。

**证明。** 令 $F_T(z)=\int_0^T f(t)e^{-zt}\,\mathrm dt$，这是整函数：有限区间上在任意紧集内可用一致可积界交换复导数与积分。固定任意 $R>0$，把半径 $R$ 的圆分成右半圆 $C_+$（从 $-iR$ 到 $iR$）及左半圆 $C_-$（从 $iR$ 到 $-iR$），均采用逆时针方向。另取路径 $C_0$ 为 $iR\to -\delta+iR\to -\delta-iR\to -iR$ 的三段折线。由于虚轴紧线段 $[-iR,iR]$ 包含在延拓开集内，可选 $\delta>0$ 足够小，使整个矩形 $-\delta\le\operatorname{Re}z\le0,\ |\operatorname{Im}z|\le R$ 在该开集内（由紧集到开集补集的距离为正）。$C_+$ 与 $C_0$ 围成的区域也在延拓开集内。

定义辅助因子
$$
 K_T(z)=\frac{e^{Tz}}z\left(1+\frac{z^2}{R^2}\right).
$$
它除原点有留数一的一阶极点外全纯。将 Cauchy 留数公式分别用于 $F_TK_T$ 的圆周路径和 $FK_T$ 的 $C_+\cup C_0$ 路径，二式相减，得到
$$
 F_T(0)-F(0)=\frac1{2\pi i}
 \left(\int_{C_+}(F_T-F)K_T\,\mathrm dz+
       \int_{C_-}F_TK_T\,\mathrm dz-
       \int_{C_0}FK_T\,\mathrm dz\right).
 \tag{118.1}
$$
对圆周上的 $z$，$|z|=R$ 意味着 $1+z^2/R^2=z(z+\bar z)/R^2$，从而
$$
 |K_T(z)|=e^{T\operatorname{Re}z}\frac{2|\operatorname{Re}z|}{R^2}.
 \tag{118.2}
$$
这个等式尤其让两个半圆的端点处因子为零。对右半圆内部 $x=\operatorname{Re}z>0$，
$$
 |F_T(z)-F(z)|\le M\int_T^\infty e^{-xt}\,\mathrm dt
 =Me^{-Tx}/x.
$$
结合 (118.2)，被积函数模长不超过 $2M/R^2$。对左半圆内部 $x<0$，有
$$
 |F_T(z)|\le M\int_0^T e^{-xt}\,\mathrm dt
 \le Me^{-Tx}/|x|,
$$
故乘上 $K_T$ 后也有同一上界。每段半圆弧长均为 $\pi R$，所以 (118.1) 的右、左半圆积分除以 $2\pi i$ 后，各自模长至多为 $M/R$。端点处延拓函数有限且 $K_T$ 为零，不影响估计。

最后在 $C_0$ 上，$F(z)(1+z^2/R^2)/z$ 连续并有界，因为路径不穿过原点。除去两端点外，路径上 $\operatorname{Re}z<0$，故 $e^{T\operatorname{Re}z}\to0$，且始终不超过一。路径具有有限长度，于是由控制收敛，$\int_{C_0}FK_T\,\mathrm dz\to0$。因此
$$
 \limsup_{T\to\infty}|F_T(0)-F(0)|\le\frac{2M}{R}.
$$
每个 $R>0$ 都允许我们各自选足够小的 $\delta$；令 $R\to\infty$ 就得到 $F_T(0)\to F(0)$，即结论。证毕。

此证明使用基本复分析中的 Cauchy 留数定理（路径分段光滑、所围区域内除了指定的一阶极点都全纯），而并不要求延拓函数在整个左半平面上全纯。

## 118.2 单调计数函数消除加权平均中的振荡

**引理 118.2。** 设 $A:[1,\infty)\to[0,\infty)$ 单调不减，$c>0$。若
$$
 \int_0^\infty (e^{-t}A(e^t)-c)\,\mathrm dt
$$
作为反常积分收敛，则 $A(x)/x\to c$。

**证明。** 令 $g(t)=e^{-t}A(e^t)$。反常积分收敛意味着任意固定长度 $\eta>0$ 的区间积分 $\int_T^{T+\eta}(g(t)-c)\,\mathrm dt\to0$，因为它是两个趋于同一极限的原积分之差。

若存在 $0<\epsilon<c$ 及无穷增大的 $T_j$ 满足 $g(T_j)\ge c+\epsilon$，则对 $0\le u\le\eta$，由 $A$ 的单调性，
$g(T_j+u)\ge e^{-u}g(T_j)\ge e^{-\eta}(c+\epsilon)$。选择固定 $\eta>0$ 使最后一项大于 $c+\epsilon/2$，则相应区间积分至少为 $\eta\epsilon/2$，矛盾。

若有无穷增大的 $T_j$ 满足 $g(T_j)\le c-\epsilon$，则在 $0\le u\le\eta$ 且 $T_j\ge\eta$ 时，
$g(T_j-u)\le e^\eta g(T_j)\le e^\eta(c-\epsilon)$。选固定 $\eta>0$ 使最后一项小于 $c-\epsilon/2$，便使区间 $[T_j-\eta,T_j]$ 的积分至多为 $-\eta\epsilon/2$，再次矛盾。因此 $g(t)\to c$。取 $t=\log x$ 得结论。证毕。

此处单调的是 $A$ 而非归一化函数 $g$，所以在跳跃的素数计数函数上同样有效。

## 118.3 将两个引理用在等差类带权素数计数上

取 $q\ge2$、$\gcd(a,q)=1$，记 $h=\varphi(q)$。定义
$$
 \psi_{q,a}(x)=\sum_{\substack{1\le n\le x\\n\equiv a\ (q)}}\Lambda(n),\qquad
 \theta_{q,a}(x)=\sum_{\substack{p\le x\\p\equiv a\ (q)}}\log p .
$$
因为各项非负，$A(x)=\psi_{q,a}(x)$ 单调不减，且 $0\le A(x)\le\psi(x)$。第 8.3 节已证明 $\psi(x)\le4x\log2$ 对 $x\ge2$ 成立；$1\le x<2$ 时 $A(x)=0$。因此 $f(t)=e^{-t}A(e^t)-1/h$ 在 $t\ge0$ 有界且局部可积。

当 $\operatorname{Re}z>0$ 时，置 $x=e^t$ 再逐项积分，
$$
 \begin{aligned}
 F(z)&=\int_0^\infty f(t)e^{-zt}\,\mathrm dt
 =\int_1^\infty A(x)x^{-z-2}\,\mathrm dx-\frac1{hz}\\
 &=\frac{D_{q,a}(z+1)}{z+1}-\frac1{hz}.
 \end{aligned}
 \tag{118.3}
$$
交换积分求和的绝对界是 $\sum_n\Lambda(n)n^{-1-\operatorname{Re}z}/(1+\operatorname{Re}z)<\infty$，因为 $\Lambda(n)\le\log n$，故交换合法。由命题 117.2，$H(z)=D_{q,a}(z+1)-1/(hz)$ 在包含闭右半平面的开集内全纯。式 (118.3) 重写为
$$
 F(z)=\frac{H(z)-1/h}{z+1}.
$$
右边除了分母可能在 $z=-1$ 出现问题外全纯；将该点从开集删去仍包含闭右半平面。因此定理 118.1 的假设都满足，$\int_0^\infty f(t)\,\mathrm dt$ 收敛，再用引理 118.2 得
$$
 \psi_{q,a}(x)=\frac{x}h+o(x).
 \tag{118.4}
$$

**定理 118.3（等差数列的素数定理）。** 固定 $q\ge2$、$\gcd(a,q)=1$，则
$$
 \pi_{q,a}(x):=\#\{p\le x:p\equiv a\pmod q\}
 \sim\frac{x}{\varphi(q)\log x}.
 \tag{118.5}
$$

**证明。** 从 (118.4) 删去所有高次素数幂：$0\le\psi_{q,a}(x)-\theta_{q,a}(x)\le\psi(x)-\theta(x)$。第 8.1 节将右端控制在 $\sqrt x\log x=o(x)$，所以 $\theta_{q,a}(x)\sim x/h$。再照命题 8.5 对该类应计入的素数逐一应用 $1/\log p=1/\log x+\int_p^x\mathrm dt/[t(\log t)^2]$，得到
$$
 \pi_{q,a}(x)=\frac{\theta_{q,a}(x)}{\log x}
      +\int_2^x\frac{\theta_{q,a}(t)}{t(\log t)^2}\,\mathrm dt.
$$
其中积分由 $\theta_{q,a}\le\psi\le4t\log2$ 和在 $\sqrt x$ 处分拆的积分估计（第 8.4 节）控制为 $O(x/(\log x)^2)=o(x/\log x)$。代入 $\theta_{q,a}$ 主项即得 (118.5)。证毕。

对模二唯一单位类一，(118.5) 给出奇素数计数主项；补回素数二，即得到普通素数定理 $\pi(x)\sim x/\log x$。于是第 116 章的 Dirichlet 密度 $1/h$ 现在也成为素数计数意义下的自然密度。全程模数固定；上述解析延拓只给出了边界局部信息，故不能从该证明自动推出对随 $x$ 增长的模数的一致误差估计。

## 习题

<div data-mb-exercise="ch118-ex01">

取 $f(t)=\sin t$。证明它有界，并直接计算其 Laplace 变换在 $\operatorname{Re}z>0$ 为 $1/(z^2+1)$。说明定理 118.1 的哪项假设不满足，以及原反常积分为何不收敛。

</div>

<div data-mb-exercise="ch118-ex02">

在定理 118.1 的证明中若移除 $1+z^2/R^2$，用完全相同的绝对值估计时，右半圆上的界将包含 $1/|\operatorname{Re}z|$。证明该界沿右半圆不可积，并说明新增因子如何消除问题。

</div>

<div data-mb-exercise="ch118-ex03">

证明引理 118.2 对 $c=0$ 也成立。提示：此时 $g(t)$ 没有负偏离，若正偏离至少 $\epsilon$，则选择足够小的固定 $\eta$ 使 $e^{-\eta}\epsilon>\epsilon/2$。

</div>

<div data-mb-exercise="ch118-ex04">

令 $j$ 为固定正整数，$A(x)=\lfloor x/j\rfloor$。计算 $A$ 的跳跃点 Dirichlet 级数 $D(s)=\sum_{n\ge1}(A(n)-A(n-1))n^{-s}$，其中 $A(0)=0$。核对 (118.3) 一样的 Laplace 变换去掉 $c=1/j$ 后确在包含闭右半平面的开集内全纯；再直接估计原反常积分的绝对值。

</div>

<div data-mb-exercise="ch118-ex05">

利用定理 118.3 证明，对固定 $q$ 的两个不同单位类 $a,b$，$\pi_{q,a}(x)-\pi_{q,b}(x)=o(x/\log x)$；并证明任意 $r$ 个互异单位类的并在素数中自然密度为 $r/\varphi(q)$。这是否给出了差值的恒定符号？解释。

</div>
