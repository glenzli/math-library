# 第五十一章　标量二阶算子在共形缩放下为何要连同曲率项一起改变

上一章证明共形变换保持零测地线的无参数路径，却一般改变 Ricci 曲率与标量曲率。现在转向标量函数的二阶微分算子：普通 Laplace–Beltrami（在 Lorentz 度量下是 d'Alembert 算子）在缩放后会出现额外的一阶项。若给函数恰当的共形权重并加入与标量曲率成比例的零阶项，这些额外项可以全部抵消。我们严格推导该变换式，再在共形平直的 FLRW 数学模型中展示它如何简化方程。

## 51.1 二阶算子本身的共形变换

沿用 $d$ 维度量 $g$、$\tilde g=e^{2u}g$ 及曲率约定。对实光滑标量函数 $f$，定义
$$
 \Box_g f=g^{ij}\nabla_i\nabla_j f,\qquad
 \langle df,dg_1\rangle_g=g^{ij}(\partial_i f)(\partial_jg_1)
$$
（$g_1$ 为任意标量函数，避免与度量符号混淆）。这一定义不依赖正定性。

**命题 51.1（d'Alembert 算子的变换）。**
$$
 \Box_{\tilde g} f=e^{-2u}\left(\Box_g f+
                         (d-2)\langle du,df\rangle_g\right).
 \tag{51.1}
$$

**证明。** Hessian 的坐标式为 $\nabla_i\nabla_j f=\partial_i\partial_j f-\Gamma^k{}_{ij}\partial_kf$。所以换联络后差为 $-C^k{}_{ij}\partial_kf$。由 (50.2)，$g^{ij}C^k{}_{ij}=2u^k-du^k=-(d-2)u^k$。再用新的逆度量 $\tilde g^{ij}=e^{-2u}g^{ij}$ 缩并即得到 (51.1)。证毕。

特别 $d=2$ 时，一阶附加项消失，故零方程 $\Box_g f=0$ 本身在二维共形变换下不需要给 $f$ 附加权重。较高维数一般不同。

## 51.2 共形协变算子的唯一配系数

记
$$
 p=\frac{d-2}{2},\qquad
 c_d=\frac{d-2}{4(d-1)},\qquad
 L_g=\Box_g-c_d\operatorname{Scal}_g .
$$
这里使用 Lorentz 号型和本书的 $\Box_g$ 记号；在 Riemann 度量的文献里算子习惯可能取整体相反号，相应的等式也随之取相反号。

**定理 51.2（共形协变恒等式）。** 对任何光滑 $f$，
$$
 L_{\tilde g}(e^{-pu}f)=e^{-(p+2)u}L_g f.
 \tag{51.2}
$$
对 $d=4$，这取 $p=1,c_d=1/6$。

**证明。** 先由标量二阶算子的乘积求导规则，
$$
 \begin{aligned}
 \Box_g(e^{-pu}f)=e^{-pu}\big[
  \Box_g f-2p\langle du,df\rangle_g+
  (p^2|du|_g^2-p\Box_g u)f\big],\\
 \langle du,d(e^{-pu}f)\rangle_g
      =e^{-pu}[\langle du,df\rangle_g-p|du|_g^2 f].
 \end{aligned}
$$
将其代入 (51.1)。因为 $d-2=2p$，交叉导数项恰抵消，剩下
$$
 \Box_{\tilde g}(e^{-pu}f)=e^{-(p+2)u}
       [\Box_g f-(p\Box_g u+p^2|du|_g^2)f].
$$
另一方面由 (50.4)，
$$
 \begin{aligned}
 -c_d\operatorname{Scal}_{\tilde g}e^{-pu}f
 &= e^{-(p+2)u}
   [-c_d\operatorname{Scal}_g f
        +2c_d(d-1)(\Box_g u)f
        +c_d(d-1)(d-2)|du|_g^2 f].
 \end{aligned}
$$
因为 $2c_d(d-1)=p$、$c_d(d-1)(d-2)=p^2$，附加的两项正好消去前式的对应项。相加即得。证毕。

在这个寻找形式的计算中，还能解释参数为什么这样选：若要求对于任意 $g,u,f$ 有
$(\Box_{\tilde g}-c\operatorname{Scal}_{\tilde g})(e^{-w u}f)$
等于 $e^{-(w+2)u}(\Box_g-c\operatorname{Scal}_g)f$，比较 $\langle du,df\rangle_g$ 的系数就必须 $w=(d-2)/2$；再比较 $\Box_g u$ 项给 $c=(d-2)/(4(d-1))$，最后梯度平方项由这些选择自动消失。任意的曲率耦合系数不具备同样的共形协变恒等式。

## 51.3 共形平直模型中标量振荡方程的化简

设四维空间平直的 FLRW 度量写成 $\tilde g=a(\eta)^2g_0$，其中
$g_0=-d\eta^2+\sum_{i=1}^3(dx^i)^2$、$a(\eta)>0$ 光滑。由例题 50.4，
$\operatorname{Scal}_{\tilde g}=6a''/a^3$。由 (51.1)，
$$
 \Box_{\tilde g}f=a^{-2}\big[-\partial_\eta^2 f
                 -2(a'/a)\partial_\eta f+\Delta_{\mathbf x}f\big].
 \tag{51.3}
$$
取抽象标量场方程
$$
 (\Box_{\tilde g}-m^2-\xi\operatorname{Scal}_{\tilde g})\phi=0,
 \tag{51.4}
$$
其中 $m\ge0,\xi\in\mathbb R$ 为固定参数；这是给定背景度量上的线性数学模型，不涉及几何与标量相互作用的反问题。

**命题 51.3（去除共形时间中的一阶项）。** 设 $\chi=a\phi$，则 (51.4) 等价于
$$
 \partial_\eta^2\chi-\Delta_{\mathbf x}\chi+
       \big(m^2a^2+(6\xi-1)a''/a\big)\chi=0.
 \tag{51.5}
$$
当 $m=0,\xi=1/6$，$\chi$ 满足平直度量下的无质量标量方程 $-\partial_\eta^2\chi+\Delta_{\mathbf x}\chi=0$。

**证明。** 由 (51.2) 在 $d=4$、基准度量 $g_0$ 的情形，
$$
 (\Box_{\tilde g}-\operatorname{Scal}_{\tilde g}/6)(a^{-1}\chi)
       =a^{-3}\Box_{g_0}\chi.
$$
因此 (51.4) 左侧化为
$a^{-3}\Box_{g_0}\chi-(m^2+(\xi-1/6)\operatorname{Scal}_{\tilde g})a^{-1}\chi$。
乘 $-a^3$，并利用 $\operatorname{Scal}_{\tilde g}=6a''/a^3$，即得 (51.5)。当 $m=0,\xi=1/6$，最后括号为零。证毕。

也可以直接从 (51.3) 对 $a^{-1}\chi$ 求导，两个一阶项抵消，核对同一结果。对于 $m=0,\xi=0$ 的最小耦合模型，仍有 $-a''/a$；不能因为背景度量共形平直，就认定这一模型也一定化成同样的平直无质量方程。

**例题 51.4（尺度因子为幂函数）。** 在 $\eta>0$ 上取 $a=\eta^q$，则 $a''/a=q(q-1)/\eta^2$。对于 $m=0,\xi=1/6$，所有 $q$ 下 (51.5) 均为同一个平直方程。对于 $m=0,\xi=0$，它变成含 $-q(q-1)/\eta^2$ 的二阶方程；仅在 $q=0$ 或 $q=1$ 等 $a''=0$ 的情形，此曲率相关项恰好消失。这个例子只比较给定背景上的标量方程数学结构，不由此判断其他类型的场或一般物质的时间演化。

## 习题

<div data-mb-exercise="ch51-ex01">

**练习 51.1。** 对 $d=2$，求 $p,c_d$。根据 (51.1) 和上一章曲率式，直接核对 (51.2) 的二维情形。

</div>

<div data-mb-exercise="ch51-ex02">

**练习 51.2。** 若 $u$ 常数，求 (51.2) 两边的共同缩放因子；解释对普通 $f$ 不乘 $e^{-pu}$ 的情况下，$L_{\tilde g} f$ 与 $L_g f$ 的关系。

</div>

<div data-mb-exercise="ch51-ex03">

**练习 51.3。** 在 $d=3$ 与 $d=6$ 中分别计算共形权重 $p$ 和曲率系数 $c_d$，并验证定理51.2 证明中两个附加项的实际系数抵消。

</div>

<div data-mb-exercise="ch51-ex04">

**练习 51.4。** 在 (51.5) 中取 $a(\eta)=\eta^2$、$m=0$，对 $\xi=0$ 和 $\xi=1/6$ 分别求零阶系数。考虑与空间坐标无关的 $\chi$，求两个对应二阶常微分方程的通解。

</div>

<div data-mb-exercise="ch51-ex05">

**练习 51.5。** 在 $d=4$ 的共形平直度量下取任意 $a>0$，$m=0,\xi=1/6$。若 $\chi$ 是平直无质量方程的一个光滑解，写出 $\phi$ 并证明它是 (51.4) 的解。再用简单的 $\chi=1$ 核对。

</div>
