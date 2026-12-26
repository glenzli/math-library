# 第三十四章　固定 Gaussian 开链两个端点的距离，整个回转半径会怎样分布

第三十章计算了无端点约束的 Gaussian 开链平方回转半径，第三十一章计算了端点相遇的闭环模型。两者之间还有整个连续的端点条件族。如果端点已经给定为某个向量 $u$，链的中心化随机部分是周期 Gaussian bridge，而条件均值是中心化直线。这不是将两个独立随机平方半径简单相加，因为直线和随机部分的内积一般不为零。本章从正交模式展开得到固定端点下的完整 Laplace 变换及均值方差，并用全期望和全方差恢复无约束模型，作为独立的一致性检验。

## 34.1　以指定端点给出条件 Gaussian 路径

沿用第三十、三十一章模型。设 $Q=qL>0$，$B(t)$ 是标准 $d$ 维 Brownian 运动，$0\le t\le1$，各坐标独立。归一化链路径 $r(Lt)=\sqrt Q B(t)$ 的端距向量为 $E=\sqrt Q B(1)$。令

$$
 W(t)=B(t)-tB(1),\qquad h(t)=t-\frac12.
$$

前面已证明 $W$ 是标准 bridge，且独立于 $B(1)$。作为连续路径随机元的独立性也可由有理时间的有限维独立性得到，因为连续路径的 Borel 信息由可数稠密时间的坐标生成。于是对任意 $u\in\mathbb R^d$ 定义给定 $E=u$ 时的条件路径为

$$
 r_u(Lt)=tu+\sqrt Q\,W(t).
 \tag{34.1}
$$

由于 $r(Lt)=tE+\sqrt Q W(t)$ 且 bridge 独立，这给出了合法的条件分布版本；并非直接对概率零的点条件事件作除法。中心化后，令 $Y=PW$（$P$ 是减去积分均值的正交投影），得

$$
 X_u(t)=h(t)u+\sqrt Q\,Y(t),
 \qquad G_u=\int_0^1|X_u(t)|^2dt .
 \tag{34.2}
$$

此处 $G_u$ 是条件平方回转半径。向量 $u$ 的方向不改变其标量概率分布，因为 Gaussian bridge 的全空间协方差在空间坐标上旋转不变；下面公式将直接给出仅依赖 $|u|^2$ 的表达。

## 34.2　确定性直线在周期模式中的系数

由引理31.1，中心化 bridge 的周期正交归一基是

$$
 c_n(t)=\sqrt2\cos(2\pi nt),\qquad
 s_n(t)=\sqrt2\sin(2\pi nt),\qquad
 \ell_n=(2\pi n)^{-2}\quad(n\ge1),
$$

每个正弦、余弦模式的协方差特征值均为 $\ell_n$。这套基是零均值 $L^2(0,1)$ 的完备基，作为 $L^2$ 展开，并不要求确定性函数 $h$ 的两端点值相同。

**引理 34.1（中心化直线的 Fourier 系数）。** 对每个 $n\ge1$，

$$
 \langle h,c_n\rangle=0,\qquad
 b_n:=\langle h,s_n\rangle=-\frac{\sqrt2}{2\pi n}.
 \tag{34.3}
$$

因而

$$
 \|h\|_{L^2}^2=\frac1{12},\qquad
 \sum_{n\ge1}b_n^2=\frac1{12},\qquad
 \sum_{n\ge1}\ell_n b_n^2=\frac1{720}.
 \tag{34.4}
$$

**证明。** 余弦积分中，$h$ 对 $t\mapsto1-t$ 反对称、余弦对称，故积分零。对正弦，分部积分：

$$
 \begin{aligned}
 \int_0^1(t-\tfrac12)\sin(2\pi nt)dt
 &=\left[-\frac{(t-\tfrac12)\cos(2\pi nt)}{2\pi n}\right]_0^1
    +\int_0^1\frac{\cos(2\pi nt)}{2\pi n}dt\\
 &=-\frac1{2\pi n}.
 \end{aligned}
$$

乘 $\sqrt2$ 得 (34.3)。直接积分 $\|h\|^2=1/12$，Parseval 给第一个级数和。又 $\ell_nb_n^2=2/(2\pi n)^4$，由第三十章已用的 $\sum n^{-4}=\pi^4/90$ 得第二个级数和。证毕。

## 34.3　条件平方和与非中心 Gaussian 积分

取所有 $Z_{in},\widetilde Z_{in}$ 为独立的标准实正态变量，$1\le i\le d$、$n\ge1$。依第三十一章 bridge 模式分解及 Parseval，(34.2) 具有精确的条件概率表示

$$
 G_u\ \overset{\rm law}=
 \sum_{i=1}^d\sum_{n\ge1}
 \Bigl(Q\ell_n Z_{in}^2+
        (\sqrt{Q\ell_n}\,\widetilde Z_{in}+b_n u_i)^2\Bigr).
 \tag{34.5}
$$

级数非负，且期望等于 $2dQ\sum\ell_n+|u|^2\sum b_n^2<\infty$，故几乎处处及 $L^1$ 收敛。方差级数也可和（下一节将显式计算），从而还在 $L^2$ 中收敛。

对一维标准 Gaussian $Z$、$\sigma\ge0,a\in\mathbb R,\lambda\ge0$，完成平方得到

$$
 \mathbb E e^{-\lambda(\sigma Z+a)^2}
 =\frac1{\sqrt{1+2\lambda\sigma^2}}\,
   \exp\left(-\frac{\lambda a^2}{1+2\lambda\sigma^2}\right).
 \tag{34.6}
$$

证明是在积分 $e^{-z^2/2-\lambda(\sigma z+a)^2}/\sqrt{2\pi}$ 的指数中，以系数 $(1+2\lambda\sigma^2)/2$ 完成平方，平移积分变量并缩放为标准 Gaussian；剩余常数指数为 $-\lambda a^2/(1+2\lambda\sigma^2)$。当 $\sigma=0$ 时两侧也直接一致。

**定理 34.2（固定端点的条件 Laplace 变换）。** 记 $z=\sqrt{2\lambda Q}$、$v=z/2$，则

$$
 \mathbb E e^{-\lambda G_u}
 =\left(\frac{\sinh v}{v}\right)^{-d}
   \exp\left(-\frac{|u|^2}{2Q}(v\coth v-1)\right).
 \tag{34.7}
$$

在 $\lambda=0$ 时右侧按连续极限取一。

**证明。** 对 (34.5) 的有限模式截断用 (34.6) 和独立性相乘，取极限（指数函数有界且平方和收敛），得到

$$
 \mathbb E e^{-\lambda G_u}
 =\prod_{n\ge1}(1+2\lambda Q\ell_n)^{-d}
  \exp\left(-\lambda |u|^2
               \sum_{n\ge1}\frac{b_n^2}{1+2\lambda Q\ell_n}\right).
$$

第一个乘积是 (31.6)，即 $(\sinh v/v)^{-d}$。第二个指数中的级数，利用 (34.3)，为

$$
 S(z)=\sum_{n\ge1}\frac{2}{(2\pi n)^2+z^2}
      =\frac{v\coth v-1}{z^2}.
$$

最后等式来自第三十章证明的 $\coth v-1/v=\sum_{n\ge1}2v/(\pi^2n^2+v^2)$，其中 $v=z/2$。再用 $\lambda=z^2/(2Q)$ 得 (34.7)。零参数极限由 $\sinh v/v\to1$、$v\coth v\to1$ 得到。证毕。

这给出了端点开放到完全闭合之间的一族精确分布。当 $u=0$，指数项消失，退回第三十一章的环链变换。当 $u\ne0$ 时，不仅随机路径的确定性均值被平移，非中心平方项的整个分布也发生改变。

## 34.4　条件均值、方差和交叉项

对 $Z$ 标准实正态，由三阶矩零以及四阶矩三，计算

$$
 \mathbb E(\sigma Z+a)^2=\sigma^2+a^2,\qquad
 \operatorname{Var}((\sigma Z+a)^2)=2\sigma^4+4\sigma^2a^2.
 \tag{34.8}
$$

**定理 34.3（条件回转半径的前两矩）。** 在固定端点 $u$ 下，

$$
 \mathbb E G_u=\frac{dQ+|u|^2}{12},\qquad
 \operatorname{Var}(G_u)=\frac{dQ^2}{360}+\frac{Q|u|^2}{180}.
 \tag{34.9}
$$

**证明。** 将 (34.8) 代入 (34.5)，利用独立性，得到有限模式均值求和、方差求和。均值和收敛，方差和亦有限，因为 $\sum\ell_n^2$ 与 $\sum\ell_n b_n^2$ 都有限。故有限平方和为 $L^2$ Cauchy 序列（尾的二阶矩等于尾方差加尾均值平方），其极限的均值、方差由级数和得到。均值为

$$
 2dQ\sum_{n\ge1}\ell_n+|u|^2\sum b_n^2
   =\frac{dQ}{12}+\frac{|u|^2}{12}.
$$

方差为

$$
 4dQ^2\sum_{n\ge1}\ell_n^2+
       4Q|u|^2\sum_{n\ge1}\ell_n b_n^2
   =\frac{dQ^2}{360}+\frac{Q|u|^2}{180},
$$

其中使用 (31.5) 和 (34.4)。证毕。

同样的结果从 (34.2) 的直接展开也可理解：

$$
 G_u=Q\int_0^1|Y(t)|^2dt+
         2\sqrt Q u\cdot\int_0^1 h(t)Y(t)dt+\frac{|u|^2}{12}.
 \tag{34.10}
$$

中间的随机交叉项均值零，却不是零变量；它的方差为 $Q|u|^2/180$。它与第一项不相关，因为中心 Gaussian 过程在整体翻号下分布不变，第一项偶、中间项奇，因此协方差为零；但没有因此得到独立性。把条件分布误写成环链平方半径加常数 $|u|^2/12$ 会遗漏这一项带来的额外方差。

## 34.5　恢复无端点约束的开链

当 $E=\sqrt Q B(1)$ 不受条件限制时，它是协方差为 $QI_d$ 的中心 Gaussian 向量，所以

$$
 \mathbb E|E|^2=dQ,\qquad\operatorname{Var}(|E|^2)=2dQ^2.
$$

用全期望公式将 (34.9) 在随机 $E$ 上平均，得到

$$
 \mathbb E R_g^2=\frac{dQ+dQ}{12}=\frac{dQ}{6}.
$$

用全方差公式，

$$
 \begin{aligned}
 \operatorname{Var}(R_g^2)
 &=\mathbb E[\operatorname{Var}(G_E\mid E)]
       +\operatorname{Var}((dQ+|E|^2)/12)\\
 &=\frac{dQ^2}{360}+\frac{dQ^2}{180}
      +\frac{2dQ^2}{144}
 =\frac{dQ^2}{45}.
 \end{aligned}
$$

结果与第三十章独立的 Neumann 谱计算吻合。还可得到端距平方与平方回转半径的协方差：

$$
 \operatorname{Cov}(|E|^2,R_g^2)
 =\operatorname{Cov}(|E|^2,(dQ+|E|^2)/12)
 =\frac{dQ^2}{6}.
 \tag{34.11}
$$

第二个等式来自先取条件期望；第一项恰是由端点相关的条件均值所解释的协方差。正相关虽强，但它不意味着从一个样本的端距唯一确定其平方回转半径，(34.9) 中的正条件方差已给出精确反例。

## 习题

<div data-mb-exercise="ch34-ex01">

**34.1　固定端点后的质心。** 从 (34.1) 求条件质心的均值并写出它的随机项；说明中心化后的均值路径是什么。

</div>

<div data-mb-exercise="ch34-ex02">

**34.2　条件方差的额外贡献。** 取 $d=3,Q=2,|u|^2=6$，求 (34.9) 的条件均值、方差，并与同参数环链的均值和方差比较。

</div>

<div data-mb-exercise="ch34-ex03">

**34.3　从变换核对前两矩。** 使用 $\log(\sinh v/v)=v^2/6-v^4/180+O(v^6)$ 和 $v\coth v-1=v^2/3-v^4/45+O(v^6)$，展开 (34.7) 的对数至 $\lambda^2$，核对 (34.9)。

</div>

<div data-mb-exercise="ch34-ex04">

**34.4　截断的确定性部分。** 仅保留前 $N$ 个周期模式时，证明同一实现的条件平方半径误差非负，并给其尾期望上界（使用 $\sum_{n>N}n^{-2}\le1/N$）。

</div>

<div data-mb-exercise="ch34-ex05">

**34.5　无约束开链的相关系数。** 由 (34.11) 和第三十章的方差，计算 $|E|^2$ 与 $R_g^2$ 的相关系数，并判断它是否随 $d,Q$ 变化。

</div>

[查看本章题解](SOLUTIONS.md#第三十四章)
