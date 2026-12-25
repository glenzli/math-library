# 第五十四章　保留光锥的无穷小对称，在平直时空中究竟有多少种

第五十至五十三章研究了共形度量的联络、曲率以及 Minkowski 时空到静态圆柱的共形嵌入。与等距变换不同，共形变换不要求所有长度保持，却要求度量在每一点只改变一个公共正比例。把这种变换微分后得到的向量场称为共形 Killing 场。本章直接解平直空间的共形 Killing 方程，证明在时空维数至少三时，所有局部解都只是至多二次的向量多项式，并给二次类型相应的局部变换。

## 54.1　无穷小共形变换的方程

设 $(M,g)$ 是维数 $d\ge2$ 的光滑伪 Riemann 流形。若光滑向量场 $X$ 满足
$$
 \mathcal L_Xg=2\sigma g
 \tag{54.1}
$$
对某个光滑标量函数 $\sigma$，则称 $X$ 为共形 Killing 场；$\sigma\equiv0$ 时就是通常 Killing 场。利用 Levi–Civita 联络的无挠、度量相容性，
$$
 \nabla_i X_j+\nabla_j X_i=2\sigma g_{ij},\qquad
 \sigma=\frac1d\nabla_i X^i .
 \tag{54.2}
$$
第二式由第一式与逆度量缩并得到。

**命题 54.1（局部流与共形性质）。** 若 $\varphi_s$ 是 $X$ 的局部流，则 (54.1) 等价于其局部流保共形结构：
$$
 \varphi_s^*g=
 \exp\left(2\int_0^s\sigma(\varphi_\tau(\cdot))d\tau\right)g .
 \tag{54.3}
$$

**证明。** 流对张量拉回的导数为 $\frac d{ds}\varphi_s^*g=\varphi_s^*(\mathcal L_Xg)$。代入 (54.1)，在固定初始点得到一个度量张量乘标量的常微分方程，其初值为 $g$，直接积分得 (54.3)。反过来若流的拉回为光滑正标量乘 $g$，在 $s=0$ 处微分即得 (54.1)，其中标量初值为一。证毕。

进一步，若换用 $\tilde g=e^{2u}g$，则
$$
 \mathcal L_X\tilde g=2(\sigma+X(u))\tilde g .
 \tag{54.4}
$$
所以同一共形类的共形 Killing 向量场完全相同，但其共形因子会改变，某个代表度量的 Killing 场在另一个代表上未必仍保持长度。

## 54.2　平直共形 Killing 方程是一组过定的线性方程

现在限定于 $\mathbb R^d$ 的非空连通开集 $\mathcal O$，取恒定非退化度量矩阵 $\eta$，可为 Lorentz 号型 $(-,+,\dots,+)$ 或 Euclid 正号型。本节要求 $d\ge3$。以平直坐标 $x^i$ 记 $X_i=\eta_{ij}X^j$，则 (54.2) 化为
$$
 \partial_iX_j+\partial_jX_i=2\sigma\eta_{ij}.
 \tag{54.5}
$$
记 $\Box_\eta\sigma=\eta^{ij}\partial_i\partial_j\sigma$，此符号不排斥 Euclid 情形的通常 Laplace。

**引理 54.2（二阶导数恒等式）。** 任意光滑解满足
$$
 \partial_i\partial_jX_k
 =\eta_{jk}\partial_i\sigma+\eta_{ik}\partial_j\sigma
                                      -\eta_{ij}\partial_k\sigma.
 \tag{54.6}
$$

**证明。** 将 (54.5) 中的指标依次取 $(j,k),(i,k),(i,j)$，分别再对 $i,j,k$ 求导。前两式相加、第三式相减。因偏导交换，含 $\partial_i\partial_k X_j$ 与 $\partial_j\partial_k X_i$ 的项抵消，留下 $2\partial_i\partial_jX_k$，右端也有共同因子二，故得 (54.6)。证毕。

**定理 54.3（共形因子至多仿射）。** 当 $d\ge3$ 时，(54.5) 的任意光滑解的 $\sigma$ 满足 $\partial_i\partial_j\sigma=0$，即为坐标的仿射函数。

**证明。** 对 (54.6) 两侧取 $\partial^k=\eta^{k\ell}\partial_\ell$。左端为 $\partial_i\partial_j(\partial^kX_k)=d\,\partial_i\partial_j\sigma$，右端是 $2\partial_i\partial_j\sigma-\eta_{ij}\Box_\eta\sigma$。于是
$$
 (d-2)\partial_i\partial_j\sigma=-\eta_{ij}\Box_\eta\sigma .
$$
再用 $\eta^{ij}$ 缩并，得到 $(2d-2)\Box_\eta\sigma=0$。因为 $d\ge3$，可先除以 $2d-2$、再除以 $d-2$，得全部二阶导数消失。梯度在连通开集上为常量（它局部常值且开集连通），从而 $\sigma$ 仿射。证毕。

这个证明不依赖度量为正定：这里的两次缩并利用的都是非退化性及 $\eta^{ij}\eta_{ij}=d$，不能因为 $\Box$ 为波动算子就把 Hessian 为零误认为某个只在 Euclid 情形成立的性质。

## 54.3　全部解的平移、转动、伸缩和二次类型

记 $x\cdot y=\eta_{ij}x^i y^j$，$x^2=x\cdot x$，允许它为负数或零。定义线性矩阵 $A$ 关于 $\eta$ 斜伴随，即 $A^{\mathsf T}\eta+\eta A=0$。

**定理 54.4（平直空间的完整局部分类）。** 对 $d\ge3$，在非空连通开集上的任意光滑共形 Killing 场唯一写成
$$
 X(x)=a+Ax+\lambda x+K_b(x),\qquad
 K_b(x)=2(b\cdot x)x-x^2 b ,
 \tag{54.7}
$$
其中 $a,b$ 为常向量、$\lambda$ 为实常数、$A$ 为上述斜伴随矩阵。对应共形因子为
$$
 \sigma(x)=\lambda+2b\cdot x .
 \tag{54.8}
$$
因此解空间维数为 $(d+1)(d+2)/2$。

**证明。** 由定理 54.3 和度量非退化性，$\sigma$ 唯一写成 (54.8)。直接微分 $K_b$ 的协变分量，
$$
 \partial_i (K_b)_j=
        2b_i x_j+2(b\cdot x)\eta_{ij}-2x_i b_j.
$$
与交换 $i,j$ 的式子相加只剩 $4(b\cdot x)\eta_{ij}$，所以这个二次场的因子为 $2b\cdot x$；而 $\lambda x$ 的因子为 $\lambda$。减去它们后，剩余场 $Y$ 有 $\sigma_Y=0$，由 (54.6) 的二阶导数全为零，于是 $Y=a+Ax$，再代回 Killing 方程给 $A^{\mathsf T}\eta+\eta A=0$。反向代入可见任意这些参数都给解。唯一性由因子固定 $\lambda,b$，再由剩余仿射场在非空开集上的唯一系数固定 $a,A$。$a,b$ 各有 $d$ 个自由度；$\lambda$ 一个，斜伴随矩阵通过 $\eta A$ 对应普通斜对称矩阵，有 $d(d-1)/2$ 个自由度。相加即得所述维数。证毕。

在四维 Minkowski 情形，维数为 $15$：四个平移、六个 Lorentz 无穷小变换、一个伸缩和四个二次场。并非每个场的流都全局定义于整个原时空，不能把局部无穷小对称的维数直接理解为一族全局无奇点的坐标变换。

## 54.4　二次场的局部流来自反演复合

平移、线性斜伴随场及伸缩的流分别是 $x\mapsto x+sa$、$x\mapsto e^{sA}x$、$x\mapsto e^{s\lambda}x$，其中前两者等距，第三者的度量乘子为 $e^{2s\lambda}$。二次场的流可以用显式有理式表示。

**定理 54.5（二次共形场的局部流）。** 对参数 $b$ 与 $s$，令
$$
 N_s(x)=1-2s(b\cdot x)+s^2b^2x^2,\qquad
 F_s(x)=\frac{x-sx^2b}{N_s(x)} .
 \tag{54.9}
$$
在从 $s=0$ 连续延拓而分母不为零的局部流域内，$F_s$ 是 $K_b$ 的流，且
$$
 F_s^*\eta=N_s(x)^{-2}\eta.
 \tag{54.10}
$$

**证明。** 在 $x^2\ne0$ 的开集上定义反演 $I(x)=x/x^2$，它在该域是自身的逆。直接微分给 $dI_x(v)=v/x^2-2x(x\cdot v)/(x^2)^2$，因而内积
$$
 \eta(dI_x v,dI_x w)=\frac{\eta(v,w)}{(x^2)^2}.
$$
反演是局部共形映射。令 $T_{-sb}(x)=x-sb$ 平移，在反演复合有定义处，
$$
 I(T_{-sb}(I(x)))=\frac{x-sx^2b}{N_s(x)}.
$$
复合中的度量乘子为 $(x^2)^{-2}((I(x)-sb)^2)^{-2}=N_s(x)^{-2}$，由 $I$ 为自身逆，复合还满足流的加法性。对 $s$ 在零处求导，给 $2(b\cdot x)x-x^2b=K_b(x)$。由于分母不为零时右侧是光滑有理式，在任意零平方长度点邻近的非零平方长度点稠密；这些流微分及度量恒等式可连续延拓至该点。于是当地由常微分方程唯一性也是 $K_b$ 的流。证毕。

如果某个初始点随 $s$ 走到 $N_s(x)=0$，式子不再提供原平直坐标内的流。以正号型的一维直线方向作简单限制，$x=rb$ 且 $b^2=1$ 时 $F_s(x)=r b/(1-sr)$，在 $s=1/r$ 可逃向无穷远。Lorentz 情形的分母零集合也要单独分析，不能把有理变换当成所有点上的全局流。

还需强调维数下限。二维 Lorentz 的双零坐标下，$g=-du\,dv$，任取光滑函数 $f(u)$、$h(v)$，向量场 $X=f(u)\partial_u+h(v)\partial_v$ 即满足 $\mathcal L_Xg=(f'(u)+h'(v))g$，所以已有无限多个不同解。定理 54.3 在 $d=2$ 不能除以 $d-2$，恰与这个事实相符。

## 习题

<div data-mb-exercise="ch54-ex01">

**练习 54.1。** 在四维 Minkowski 上将普通斜对称 $\eta A$ 的六个分量分成空间转动及时间—空间变换，核对一个时间—空间生成元 $X=x^1\partial_t+t\partial_{x^1}$ 是 Killing 场。

</div>

<div data-mb-exercise="ch54-ex02">

**练习 54.2。** 在一般维数与非退化恒定度量下直接核对 $\partial_iK_b^i=2d(b\cdot x)$，并求 $K_b$ 的二阶偏导。

</div>

<div data-mb-exercise="ch54-ex03">

**练习 54.3。** 对平直空间的伸缩场 $X=x$ 写出其在 $\tilde g=e^{2u(x)}\eta$ 上的共形因子。若取 $u=-\log|x|$ 于 Euclid 去原点空间，说明它是否为新度量的 Killing 场。

</div>

<div data-mb-exercise="ch54-ex04">

**练习 54.4。** 若 $b^2=0$，化简 (54.9)；在 $x^2=0$ 且初始 $b\cdot x\ne0$ 时求流的公式，并说明局部流的分母条件。

</div>

<div data-mb-exercise="ch54-ex05">

**练习 54.5。** 在二维双零坐标的任意开矩形上，证明每个共形 Killing 场都具有 $f(u)\partial_u+h(v)\partial_v$ 的形式。

</div>
