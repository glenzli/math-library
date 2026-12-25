# 第五十五章　共形对称没有保住所有长度，为什么仍能给光线严格的守恒量

通常 Killing 场沿 affinely 参数化的测地线给守恒内积；共形 Killing 场允许度量按比例改变，看起来这一守恒律会失效。但零测地线的切向量具有零平方长度，正好消掉额外的共形因子。本章将这一事实写成几何守恒量，连接前章分类的 Minkowski 对称与共形圆柱的时间平移，再把同一思想推广到无迹的散度零对称张量。

## 55.1　共形 Killing 方程在零测地线上自动去掉迹

设 $(M,g)$ 为光滑 Lorentz 流形，$X$ 是共形 Killing 场，因子为 $\sigma$，即 $\mathcal L_Xg=2\sigma g$。令 $\gamma(\lambda)$ 为仿射参数化测地线、$k=d\gamma/d\lambda$，故 $\nabla_k k=0$。测地线的平方速度 $g(k,k)=\epsilon$ 是常数（由度量相容性），其值可以为零、负数或正数。

**定理 55.1（测地线内积演化）。**
$$
 \frac d{d\lambda}g(X,k)=\sigma(\gamma(\lambda))\,\epsilon .
 \tag{55.1}
$$
尤其当 $\gamma$ 是零测地线时，$g(X,k)$ 是严格常量。

**证明。** 由度量相容性及测地线方程，左边为 $g(\nabla_k X,k)+g(X,\nabla_k k)=g(\nabla_k X,k)$。而共形 Killing 方程对两个相同切向 $k$ 取值给 $2g(\nabla_k X,k)=2\sigma g(k,k)$。代入即得。证毕。

这个守恒量依赖仿射参数的整体尺度：若原参数乘一个常数，则切向和内积相应缩放，但沿同一参数化曲线的常量性不变。若不用仿射参数，$\nabla_k k=\kappa k$ 的额外项会使内积出现因子 $\kappa g(X,k)$。因此不能省略仿射条件就直接声称内积守恒。

由第五十章，若换为 $\tilde g=e^{2u}g$，沿零测地线可令 $d\tilde\lambda=e^{2u}d\lambda$，于是 $\tilde k=e^{-2u}k$。再由 (54.4) 知 $X$ 仍为共形 Killing 场，精确地有
$$
 \tilde g(X,\tilde k)=g(X,k).
 \tag{55.2}
$$
这是在选择了上述匹配的两种仿射尺度后的同一守恒量，不是只保留无参数轨迹的说法。类时测地线一般不保形，也不满足 $\epsilon=0$；例如在单位固有时参数下，$g(X,k)'=-\sigma$，只有 Killing 情形或沿轨迹 $\sigma=0$ 等额外条件才保持。

## 55.2　平直时空的常量不必都来自普通等距变换

在 $\mathbb R^{1,d-1}$ 中沿用 (54.7) 记号。未来零测地线为
$$
 x(\lambda)=x_0+\lambda k,\qquad
 k\cdot k=0,\quad k^0>0,
$$
其中 $k$ 为非零常向量。平移和线性斜伴随场分别给 $a\cdot k,(Ax)\cdot k$。伸缩场 $X=x$ 给 $x\cdot k=x_0\cdot k$，二次场给
$$
 K_b(x)\cdot k=2(b\cdot x)(x\cdot k)-x^2(b\cdot k).
 \tag{55.3}
$$

**命题 55.2（零直线的二次共形荷）。** 式 (55.3) 沿上述零直线的值精确为
$$
 2(b\cdot x_0)(x_0\cdot k)-x_0^2(b\cdot k).
 \tag{55.4}
$$

**证明。** 设 $C=x_0\cdot k$。沿线有 $x\cdot k=C$、$x^2=x_0^2+2\lambda C$，且 $b\cdot x=b\cdot x_0+\lambda b\cdot k$。将三式代入 (55.3)，含 $\lambda$ 的两项恰抵消。证毕。

这些荷的生成元是独立的向量场，不表示它们作为同一条零测地线上的数值彼此函数独立。有些荷之间存在代数约束。例如全部二次荷可以合成一个向量 $2(x\cdot k)x-x^2k$，与 $k$ 的内积是 $2(x\cdot k)^2$；该向量与自身的平方内积为零，因为 $k^2=0$。因此列出十五个四维共形生成元，不意味着零测地线需要十五个独立参数。

## 55.3　静态共形圆柱的时间平移给原 Minkowski 一种正守恒量

沿用第五十三章四维共形圆柱的坐标 $u=t-r,\ v=t+r$、$U=\arctan u,\ V=\arctan v,\ T=U+V,\ R=V-U$。圆柱代表度量
$$
 \widehat g=\Omega^2g=-dT^2+dR^2+\sin^2R\,d\Omega_2^2,\qquad
 \Omega=\cos T+\cos R
$$
不依赖 $T$，所以 $\partial_T$ 是 $\widehat g$ 的单位类时 Killing 场。将它拉回原 Minkowski 域，从共形类不变性知它必是 Minkowski 的共形 Killing 场。可直接计算：
$$
 \partial_T=\tfrac12(\partial_U+\partial_V)
 =\tfrac12[(1+u^2)\partial_u+(1+v^2)\partial_v]
 =\frac{1+t^2+r^2}{2}\partial_t+tr\,\partial_r.
 \tag{55.5}
$$
在 $r=0$ 的径向表达可光滑改写为 Cartesian 向量场 $X=\frac12(1+t^2+|{\bf x}|^2)\partial_t+t\sum_j x^j\partial_{x^j}$。它正是前章的 $\frac12(a+K_b)$，$a=e_0$、$b=-e_0$，其中 $e_0=\partial_t$、$e_0\cdot e_0=-1$，故 $b\cdot x=t$，其共形因子为 $t$。

**命题 55.3（圆柱时间荷严格正）。** 对原平直时空上任意非零未来仿射零切向量 $k$，令 $E=-g(X,k)$。则
$$
 E=\tfrac12(1+t^2+r^2)k^0-t\,{\bf x}\cdot{\bf k}>0,
 \tag{55.6}
$$
且沿零测地线恒定。若按 $d\widehat\lambda=\Omega^2d\lambda$ 的仿射尺度改到圆柱，则 $E=dT/d\widehat\lambda$。

**证明。** 由 (55.5) 直接求内积得到 (55.6)。$X$ 的时间分量正，且
$$
 g(X,X)=-\tfrac14[(1+(t-r)^2)(1+(t+r)^2)]<0,
$$
所以是未来类时场；也可从 $\widehat g(X,X)=-1$ 推得。对未来零向量 $|{\bf k}|=k^0>0$，Cauchy–Schwarz 给
$$
 E\ge\tfrac12[1+(|t|-r)^2]k^0>0 .
$$
守恒性来自定理 55.1，圆柱解释则由 (55.2) 得 $E=-\widehat g(\partial_T,\widehat k)=dT/d\widehat\lambda$。证毕。

这里“正荷”并不意味着原 Minkowski 度量真的以 $T$ 为静态 Killing 时间。它是同一零直线在另一代表度量的时间平移荷，适当重参数化后恰与原共形向量场的荷匹配。

## 55.4　无迹张量的散度方程也有类似的共形守恒律

从曲线守恒推广到场的局域守恒。设 $T^{ij}$ 是光滑对称二阶逆变张量，$\nabla_i T^{ij}=0$，记其迹 $\operatorname{tr}_gT=g_{ij}T^{ij}$。定义向量流
$$
 J^i=T^{ij}X_j .
$$

**定理 55.4（共形流的散度恒等式）。**
$$
 \nabla_iJ^i=\sigma\operatorname{tr}_gT .
 \tag{55.7}
$$
因此若 $T$ 无迹，则任一共形 Killing 场都产生散度零的流。

**证明。** 乘积求导给 $\nabla_iJ^i=(\nabla_iT^{ij})X_j+T^{ij}\nabla_iX_j$。第一项为零；由于 $T$ 对称，第二项等于 $T^{ij}(\nabla_iX_j+\nabla_jX_i)/2=\sigma T^{ij}g_{ij}$，得结论。证毕。

在有定向体积形式 $\mathrm{vol}_g$ 的区域，$\nabla_iJ^i=0$ 等价于 $d(\iota_J\mathrm{vol}_g)=0$。因此对具有紧致分片光滑边界的域 $\mathcal U$，Stokes 定理给
$$
 \int_{\partial\mathcal U}\iota_J\mathrm{vol}_g=0.
 \tag{55.8}
$$
积分使用边界定向，不要求边界处处非零法向量长度；此微分形式写法也可处理零边界。若两个切片之间的侧边通量为零，就得到相应的积分荷相等。在无穷区间上使用这种说法，必须另有收敛条件及控制边界通量的论证。

**推论 55.5（张量与流的共形权重）。** 若 $T$ 对称、散度零且无迹，在 $\tilde g=e^{2u}g$ 下取
$$
 \tilde T^{ij}=e^{-(d+2)u}T^{ij}.
 \tag{55.9}
$$
则 $\widetilde{\nabla}_i\tilde T^{ij}=0$ 且 $\operatorname{tr}_{\tilde g}\tilde T=0$，并且同一个共形场 $X$ 的流满足
$$
 \tilde J^i=e^{-du}J^i,\qquad
 \iota_{\tilde J}\mathrm{vol}_{\tilde g}=\iota_J\mathrm{vol}_g .
 \tag{55.10}
$$

**证明。** 迹为 $e^{-du}\operatorname{tr}_gT=0$。由共形联络差 (50.2)，对未缩放的逆变张量，
$$
 \begin{aligned}
 \tilde\nabla_i T^{ij}
 &=\nabla_iT^{ij}+C^i{}_{ik}T^{kj}+C^j{}_{ik}T^{ik}\\
 &=\nabla_iT^{ij}+(d+2)u_iT^{ij}
                     -(\operatorname{tr}_gT)u^j.
 \end{aligned}
$$
再乘标量 $e^{-(d+2)u}$ 并使用乘积求导，正好抵消梯度项，故新散度仍零。新度量下降的 $X_j$ 为 $e^{2u}$ 乘旧 $X_j$，所以 $\tilde J=e^{-du}J$。体积形式在同一定向下缩放为 $e^{du}\mathrm{vol}_g$，与向量流的因子相消。证毕。

这是一个纯张量的变换律：需要无迹、对称、散度零三个条件，并明确逆变分量的缩放；不能假设任意具有物理意义的应力张量在改了背景度量以后天然遵守 (55.9)。

## 习题

<div data-mb-exercise="ch55-ex01">

**练习 55.1。** 在 Minkowski 中取未来零直线 $x(\lambda)=(\lambda,\lambda,1,0)$，求伸缩荷 $x\cdot k$，并对 $b=e_0$ 求二次荷 (55.3)。

</div>

<div data-mb-exercise="ch55-ex02">

**练习 55.2。** 在同一平直空间取单位类时直线 $x(s)=x_0+sU$、$U^2=-1$，求伸缩荷随 $s$ 变化的公式，与 (55.1) 对照。

</div>

<div data-mb-exercise="ch55-ex03">

**练习 55.3。** 对 (55.5) 的圆柱时间场，沿固定 $u=u_0$ 的向外径向零直线以 $v$ 为原仿射参数，直接求 $E$，并从第五十三章的仿射尺度核对 $dT/d\widehat\lambda$。

</div>

<div data-mb-exercise="ch55-ex04">

**练习 55.4。** 在 $d$ 维平直时空取常张量 $T^{ij}=c\eta^{ij}$、常数 $c\ne0$，计算伸缩场 $X=x$ 的流散度，解释为什么不能套用无迹条件下的守恒律。

</div>

<div data-mb-exercise="ch55-ex05">

**练习 55.5。** 对称无迹散度零张量在共形缩放下采用 (55.9)。求相应协变张量 $\tilde T_{ij}$ 关于 $T_{ij}$ 的缩放，并在 $d=4$ 时明确其权重。

</div>
