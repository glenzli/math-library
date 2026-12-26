# 第三十八章　从透视函数的对偶集合读出次梯度与近端点：支撑最优面和欧氏投影

上一章证明闭透视函数 $P_f$ 的本质是闭凸集 $C_f=\{(p,r):f^*(p)+r\le0\}$ 的支撑函数。这一表示不仅解释凸性和零尺度边界，还让两个常用的凸分析操作变得尤为直接：次梯度对应支持极大点，近端点则可以通过对 $C_f$ 作一次欧氏投影获得。本章在不要求原函数处处可微或有限的条件下建立这些关系，并在范数与二次除尺度函数上给出可以手工复算的完整结果。

## 38.1　支撑函数的共轭与次梯度

设 $C\subset\mathbb R^d$ 为非空闭凸集。定义支撑函数 $\sigma_C(y)=\sup_{c\in C}c\cdot y$。它是真下半连续凸函数，可能在某些方向取 $+\infty$。集合指示函数 $\iota_C$ 的共轭依定义就是 $\sigma_C$，再由闭凸双共轭定理，

$$
 \sigma_C^*=\iota_C.
 \tag{38.1}
$$

对 $y\in\operatorname{dom}\sigma_C$，定义次梯度 $u\in\partial\sigma_C(y)$ 为对所有 $z$ 满足

$$
 \sigma_C(z)\ge\sigma_C(y)+u\cdot(z-y).
$$

由 Fenchel 共轭等号条件，次梯度等价于
$\sigma_C(y)+\sigma_C^*(u)=u\cdot y$。结合 (38.1) 得

$$
 \partial\sigma_C(y)=\{u\in C:u\cdot y=\sigma_C(y)\}.
 \tag{38.2}
$$

所以次梯度集合正是该方向达到支撑值的最优面，允许为空。由于 $C$ 可能无界，即使支撑值有限，也可能只有逼近该值的序列而没有达到点。若 $y=0$，则 $\sigma_C(0)=0$，全部 $u\in C$ 都满足等号，故 $\partial\sigma_C(0)=C$。

特别取 $C=C_f$，由定理37.1 立刻得到

$$
 P_f^*=\iota_{C_f},\qquad
 \partial P_f(x,t)=\{(p,r)\in C_f:p\cdot x+rt=P_f(x,t)\},
 \tag{38.3}
$$

对有限值点成立，而在无穷值点按定义次梯度为空。

## 38.2　正尺度与零尺度的次梯度分支

首先考察 $t>0$ 且 $z=x/t\in\operatorname{dom}f$。任何 $(p,r)\in C_f$ 满足 $r\le-f^*(p)$，所以

$$
 p\cdot x+rt\le t[p\cdot z-f^*(p)]\le t f(z).
$$

因为 $t>0$，第一个不等式取等当且仅当 $r=-f^*(p)$；第二个取等当且仅当 $p\in\partial f(z)$。由 (38.3) 即有

$$
 \partial P_f(x,t)=
 \{(p,-f^*(p)):p\in\partial f(x/t)\},
 \quad t>0,\ f(x/t)<\infty.
 \tag{38.4}
$$

若 $f$ 在 $z=x/t$ 附近有限且可微，则 $p=\nabla f(z)$ 唯一，而且由 Fenchel 等号 $-f^*(p)=f(z)-p\cdot z$，得到通常的正尺度导数公式

$$
 \nabla_x P_f(x,t)=\nabla f(z),\qquad
 \partial_t P_f(x,t)=f(z)-z\cdot\nabla f(z).
 \tag{38.5}
$$

相比之下，$t=0$ 时即使 $P_f(x,0)=f^\infty(x)$ 有限，最后一维系数不再影响线性支撑值，所以

$$
 \partial P_f(x,0)
 =\{(p,r):f^*(p)<\infty,\ p\cdot x=f^\infty(x),
                                    \ r\le-f^*(p)\}.
 \tag{38.6}
$$

因此可能有整个向下的半直线当作次梯度尺度分量。如果 $x=0$，则所有 $p$ 都满足零方向支持等式，得到 $\partial P_f(0,0)=C_f$。

例如取一维 $f(z)=\sqrt{1+z^2}$，它的共轭为 $f^*(p)=-\sqrt{1-p^2}$ 当 $|p|\le1$，其他处取无穷（可直接在共轭定义中求极值或取渐近极限）。此时 $f^\infty(x)=|x|$，所以在 $x>0,t=0$，有 $p=1,r\le0$；在 $x<0,t=0$，有 $p=-1,r\le0$。这并不与正尺度上函数光滑相矛盾，因为整个透视定义还必须保持负尺度不可行的闭边界。

## 38.3　近端点等于原向量减去缩放对偶投影

给定真下半连续凸函数 $F$，记 $\operatorname{prox}_{\gamma F}(y)$ 为

$$
 \mathop{\arg\min}_{v\in\mathbb R^d}
        \left(F(v)+\frac1{2\gamma}\|v-y\|^2\right),
               \quad\gamma>0.
 \tag{38.7}
$$

该近端点唯一，当 $F=\sigma_C$ 时可直接求出。记 $\Pi_C(z)$ 为到闭凸集 $C$ 的欧氏最近点投影（有限维且非空闭凸保证存在唯一）。

**定理 38.1（支撑函数近端投影公式）。** 对任意非空闭凸集 $C$、$\gamma>0,y\in\mathbb R^d$，

$$
 \operatorname{prox}_{\gamma\sigma_C}(y)
       =y-\gamma\Pi_C(y/\gamma).
 \tag{38.8}
$$

特别

$$
 \operatorname{prox}_{\gamma P_f}(y)=y-\gamma\Pi_{C_f}(y/\gamma).
 \tag{38.9}
$$

**证明。** 令 $c=\Pi_C(y/\gamma)$、$v=y-\gamma c$。由投影变分不等式，对所有 $z\in C$，

$$
 (y/\gamma-c)\cdot(z-c)\le0,
 \quad\text{即}\quad v\cdot z\le v\cdot c .
$$

故 $\sigma_C(v)=v\cdot c$ 为有限值且在 $c$ 处取得，于是由 (38.2) 有 $c\in\partial\sigma_C(v)$。又 $(v-y)/\gamma=-c$，于是

$$
 0\in\partial\sigma_C(v)+(v-y)/\gamma .
$$

这是 (38.7) 的充分最优条件，直接把次梯度不等式和二次项展开相加便有目标对任意其他点至少增加 $\|z-v\|^2/(2\gamma)$。因此 $v$ 是唯一近端点，证明 (38.8)。取 $C=C_f$ 即得 (38.9)。证毕。

这一定理不要求 $C$ 有界、不要求其包含零，也不需要原始 $P_f$ 在零尺度处光滑。虽然公式同时可由一般的 Moreau 分解得到，这里使用投影不等式的独立证明强调了实际对偶投影如何提供一个有效的最优次梯度证书。

## 38.4　范数透视的近端点拆成两个简单投影

取 $f(z)=\|z\|_2$。由 Cauchy–Schwarz，共轭 $f^*(p)$ 在 $\|p\|_2\le1$ 时为零，否则沿 $p$ 方向放大原变量可使上确界无穷，故

$$
 C_f=\{p:\|p\|_2\le1\}\times(-\infty,0].
$$

其投影在两个坐标块上独立。设输入 $y=(u,s)$，则

$$
 \Pi_{C_f}(y/\gamma)
 =\left(\frac{u/\gamma}{\max(1,\|u\|_2/\gamma)},
                      \min(s/\gamma,0)\right).
$$

代入 (38.9)，得到

$$
 \operatorname{prox}_{\gamma P_f}(u,s)
       =\left(\left(1-\frac{\gamma}{\|u\|_2}\right)_+u,
                                     \max(s,0)\right).
 \tag{38.10}
$$

第一分量在 $u=0$ 时定义为零。这里 $a_+=\max(a,0)$。可见原变量的范数近端缩减和尺度的非负投影完全解耦，这也直接符合 (37.6) 中 $P_f(x,t)=\|x\|+\iota_{[0,\infty)}(t)$ 的可分结构。

## 38.5　二次透视的近端点由单变量方程精确决定

取 $f(z)=\|z\|_2^2/2$，其共轭为 $f^*(p)=\|p\|_2^2/2$，所以

$$
 C_f=\{(p,r):r+\|p\|_2^2/2\le0\}.
 \tag{38.11}
$$

给定 $y=(u,s)$、$\gamma>0$，记 $(a,b)=y/\gamma=(u/\gamma,s/\gamma)$。若 $b+\|a\|_2^2/2\le0$，则 $(a,b)\in C_f$，投影即本身，因此近端点为 $(0,0)$。

若 $b+\|a\|_2^2/2>0$，考虑方程

$$
 H(\lambda):=\lambda-b-
            \frac{\|a\|_2^2}{2(1+\lambda)^2}=0,
                 \qquad\lambda\ge0 .
 \tag{38.12}
$$

因为 $H(0)<0$、$H(\lambda)\to+\infty$，且

$$
 H'(\lambda)=1+\frac{\|a\|_2^2}{(1+\lambda)^3}>0,
$$

所以恰有一个严格正根。定义

$$
 p=\frac{a}{1+\lambda},\qquad r=b-\lambda.
 \tag{38.13}
$$

由根方程，$r=-\|p\|_2^2/2$，故 $(p,r)\in C_f$ 且位于其边界。为证明它是投影，对任意 $(q,z)\in C_f$，有

$$
 \begin{aligned}
 ((a,b)-(p,r))\cdot((q,z)-(p,r))
 &=\lambda[p\cdot(q-p)+z-r]\\
 &\le\lambda[p\cdot(q-p)-\|q\|^2/2+\|p\|^2/2]\\
 &=-\lambda\|q-p\|^2/2\le0 .
 \end{aligned}
$$

此即欧氏投影的充要变分不等式，所以 $\Pi_{C_f}(a,b)=(p,r)$。最后由 (38.9) 得

$$
 \operatorname{prox}_{\gamma P_f}(u,s)
             =(\gamma\lambda p,\gamma\lambda).
 \tag{38.14}
$$

这里正尺度输出由根的正性保证；另一分支输出为零尺度原点，恰是 (37.7) 允许的唯一零尺度有限值点。因根函数严格单调，可以用区间二分保证找到唯一正根；选足够大的上端点使 $H>0$ 即可。这个推导通过投影直接得到，并未假定输入尺度本来为正，也无需直接对 $t=0$ 处的除尺度表达式微分。

**小结。** 支撑函数的共轭是对偶闭凸集的指示函数，次梯度是达到支持值的最优面，而近端点是缩放输入减去对偶集合投影。透视函数因此在正尺度、零尺度上拥有统一的最优性证书。范数例子给独立坐标投影，平方范数例子则归结为严格单调的单变量方程。

## 习题

<div data-mb-exercise="ch38-ex01">

取 $f(z)=az+b$，其中 $a,b$ 为固定实数。求 $t>0$ 时的 $\partial P_f(x,t)$；再求 $t=0$ 时的次梯度集合并解释差异。

</div>

<div data-mb-exercise="ch38-ex02">

取一维 $f(z)=|z|$，$\gamma=2$，计算输入 $(u,s)=(5,-1)$ 和 $(1,3)$ 的 $\operatorname{prox}_{\gamma P_f}$。

</div>

<div data-mb-exercise="ch38-ex03">

对一维平方函数 $f(z)=z^2/2$ 取 $\gamma=1$。输入 $(u,s)=(2,-3)$ 时判别其分支并求近端点。

</div>

<div data-mb-exercise="ch38-ex04">

仍取上一题的 $f$ 和 $\gamma=1$，但输入 $(u,s)=(2,1/2)$。证明 (38.12) 的正根恰为一，求近端点，并检查在该正尺度点上的原始近端最优性。

</div>

<div data-mb-exercise="ch38-ex05">

设 $f=\iota_D$，其中 $D$ 为非空闭凸集。由 (38.8) 及定理37.2，证明对于任意 $\gamma>0$，闭透视的近端映射实际上与 $\gamma$ 无关，并说明其具体几何含义。

</div>
