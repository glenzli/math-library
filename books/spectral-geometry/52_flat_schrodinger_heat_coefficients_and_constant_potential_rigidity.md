# 第五十二章　平直环面上放入一个势函数，热迹怎样认出它的均值、方差和梯度能量

上一章的输运递推给出了闭流形短时热核。本章在任意维平直环面上继续计算两个系数。因为几何体积密度为一，递推只依赖普通平直 Laplace 算子和势函数，使一些谱信息可以写得非常明确。特别地，均值和平方积分足以判定一个光滑实势是否可能与常势等谱；第三个势相关系数还把三次矩与梯度能量联系起来。

## 52.1 平直坐标中的输运递推

设 $T=\mathbb R^n/\Lambda$ 为满维格的平直环面，$V:T\to\mathbb R$ 光滑，$H=-\Delta+V$。在小正规邻域内选两点 $x,y$ 的一致 Euclidean 提升，体积密度 $j_y=1$。记 $D=\Delta_x-V(x)$，上一章 (51.4) 化成

$$
 u_0=1,\qquad
 u_k(x,y)=\int_0^1 s^{k-1}
                     (D u_{k-1})(y+s(x-y),y)\,ds,\quad k\ge1.
 \tag{52.1}
$$

由局部提升独立性（周期势及局部相对坐标），这定义了环面邻近对角线的系数。取 $k=1$，得到

$$
 u_1(x,y)=-\int_0^1 V(y+s(x-y))\,ds .
 \tag{52.2}
$$

对第一个变量作阶数为 $|\alpha|$ 的多重偏导，每次关于 $x$ 微分均带出一个因子 $s$，所以

$$
 \boxed{\partial_x^\alpha u_1(y,y)
                  =-\frac{\partial^\alpha V(y)}{|\alpha|+1}.}
 \tag{52.3}
$$

尤其 $u_1(y,y)=-V(y)$，但 $\Delta_xu_1(y,y)=-\Delta V(y)/3$，并不是先代入对角函数再求导所得的 $-\Delta V(y)$。这是两点输运系数里容易混淆的区别。

## 52.2 第二对角系数

由 (51.5) 与 (52.3)，

$$
 \boxed{u_2(y,y)=\frac12(Du_1)(y,y)
           =\frac12V(y)^2-\frac16\Delta V(y).}
 \tag{52.4}
$$

若 $V$ 常值，式子显然为 $V^2/2$，与原热核乘 $e^{-tV}$ 的二阶项吻合。若 $V$ 变化，不仅存在平方项，还有一个积分后消失的 Laplace 项。因此对角热核与整体热迹的第二系数也不完全相同。这使得只从总体谱中恢复局部势函数的问题更难。

## 52.3 第三对角系数与梯度项

要求 $u_3(y,y)$，先定义两点函数 $Q(x,y)=(D u_1)(x,y)$。由 $u_2(x,y)=\int_0^1 sQ(y+s(x-y),y)\,ds$，对 $x$ 两次微分后再置 $x=y$，得到

$$
 \Delta_x u_2(y,y)=\int_0^1 s^3\,ds\;\Delta_x Q(y,y)
                     =\frac14\Delta_x Q(y,y).
 \tag{52.5}
$$

而 $Q=\Delta_x u_1-Vu_1$，用 Laplace 乘积公式，

$$
 \Delta_x Q=\Delta_x^2u_1-(\Delta V)u_1
                  -2\langle\nabla V,\nabla_xu_1\rangle
                  -V\Delta_xu_1.
$$

由 (52.3)，在对角代入各项：

$$
 \Delta_x Q(y,y)=-\tfrac15\Delta^2 V
                    +\tfrac43 V\Delta V+|\nabla V|^2.
$$

再用 (51.5) 的 $k=3$ 情形，即 $u_3(y,y)=\tfrac13(\Delta_xu_2(y,y)-Vu_2(y,y))$，得到

$$
 \boxed{u_3(y,y)=-\frac1{60}\Delta^2 V
             +\frac16V\Delta V+\frac1{12}|\nabla V|^2-\frac16V^3.}
 \tag{52.6}
$$

这些系数中势 $V$ 及其各空间导数均在点 $y$ 取值。注意最高导数项 $\Delta^2V$ 系数为负：如果改用正谱 Laplace 算子 $-\Delta$，含奇数次 $\Delta$ 的项须改变符号，但不能只改变单个系数。

## 52.4 整体热迹的前三个非平凡系数

由上一章的严格有限阶核展开，取 $m=3$，一致余项在积分后仍为同阶。环面无边界，且 $\int\Delta V=0,\ \int\Delta^2 V=0$、$\int V\Delta V=-\int|\nabla V|^2$。把 (52.2)、(52.4)、(52.6) 的对角值积分，

$$
 \boxed{\begin{aligned}
 \operatorname{Tr}(e^{-tH})=(4\pi t)^{-n/2}
   \Big[\,|T|&-t\int_T V+\frac{t^2}{2}\int_T V^2\\
            &-t^3\int_T\left(\frac16V^3+\frac1{12}|\nabla V|^2\right)
             +O(t^4)\Big].
 \end{aligned}}
 \tag{52.7}
$$

积分采用平直体积元。零势时非零多项式系数为零，这与平直环面用 Poisson 求和所得的指数小余项一致。常势 $c$ 时，(52.7) 的括号恰为 $|T|(1-ct+c^2t^2/2-c^3t^3/6)+O(t^4)$。但变化势的第三系数不是简单的点态指数 $e^{-tV}$ 积分，因为扩散读取了空间变化，出现梯度能量。

例如单位圆周坐标 $\theta\in[0,2\pi)$，取 $V=c+a\cos\theta$，则

$$
 \begin{aligned}
 \int V&=2\pi c,&
 \int V^2&=2\pi c^2+\pi a^2,\\
 \int V^3&=2\pi c^3+3\pi c a^2,&
 \int|V'|^2&=\pi a^2 .
 \end{aligned}
$$

因此在均值之外，第二系数已经能识别振幅的绝对值；第三系数还包含导数的频率尺度。

## 52.5 常势的等谱刚性及其限度

**定理 52.1。** 平直环面上，若光滑实势的算子 $-\Delta+V$ 与某常势算子 $-\Delta+c$ 等谱（包含重数），则 $V\equiv c$。

**证明。** 等谱使所有正时间的热迹相等。由渐近系数唯一性（逐次扣除已知项、除以对应幂并取极限），(52.7) 的一次与二次系数给 $\int V=c|T|$ 和 $\int V^2=c^2|T|$。故

$$
 \int_T(V-c)^2=\int V^2-2c\int V+c^2|T|=0 .
$$

实值性、平方非负、连续性及体积元在任何开集上有正质量，迫使 $V\equiv c$。证毕。

同样，如果允许两个不同的平直环面但光滑实势算子的谱相同，并且一侧为常势，则热迹领先项首先给相同维数和体积，后面相同论证说明另一侧的势必须取同一常值。这并不说明格本身由谱唯一恢复：本书第四十四章的等谱非等距平直环面就是反例。

一般非恒定势也不能从前三个系数唯一恢复。首先平移势函数导致算子由平移的酉变换共轭，故全谱保持；单项 Fourier 频率的相位便可能无法从谱中区分。第三个系数还只给 $\int V^3$ 与 $\int|\nabla V|^2$ 的某个线性组合，而非两个独立量。一个特例是 $V=c+a\cos(k\theta)$（正整数 $k$）。前两个系数确定 $c$ 与 $a^2$，第三个系数确实确定 $a\ne0$ 时的 $k^2$，因为三次矩不依赖 $k$，而梯度能量为 $\pi k^2a^2$。这是在预先限定函数族的情况下可以识别频率，不是一般势函数的谱逆问题已解决。

## 习题

<div data-mb-exercise="ch52-ex01">

**练习 52.1。** 由 (52.2) 直接求对角处 $\nabla_x u_1$ 和 $\Delta_x u_1$，说明若先令两点相等会错过什么系数。

</div>

<div data-mb-exercise="ch52-ex02">

**练习 52.2。** 对平直环面上的常势 $c$，由 (52.4)、(52.6) 求两个系数并核对 $e^{-tc}$ 的 Taylor 展开。

</div>

<div data-mb-exercise="ch52-ex03">

**练习 52.3。** 在长度 $2\pi$ 圆上取 $V(\theta)=2+\cos(3\theta)$，计算 (52.7) 括号中 $t,t^2,t^3$ 的系数。

</div>

<div data-mb-exercise="ch52-ex04">

**练习 52.4。** 若平直环面光滑实势满足 $\int V^2=(\int V)^2/|T|$，证明 $V$ 常值；将其解释为热迹前两项势相关系数之间的等号条件。

</div>

<div data-mb-exercise="ch52-ex05">

**练习 52.5。** 对圆上的两个单频势 $V=c+a\cos(k\theta)$ 和 $\widetilde V=\widetilde c+\widetilde a\cos(\widetilde k\theta)$，$k,\widetilde k$ 为正整数且 $a,\widetilde a$ 非零。若三项势相关热系数相同，求两者参数之间的关系；说明振幅符号为什么不必相同。

</div>

[查看本章题解](SOLUTIONS.md#第五十二章)
