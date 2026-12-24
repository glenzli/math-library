# 第二十八章　不完全 Gamma 积分：从半个钟形到指数小的尾巴

把 Gamma 密度从某一点往右积分，截点靠近平均值时会留下一个可观比例，截点远在平均值右侧时却只留下极小的尾部。两种情形都能用上一章的 Gaussian 坐标描述，但不能直接把截点减去平均值再除以标准差：距离变远后，非二次相位会改变指数本身。这里先把相位精确化为二次，再单独估计振幅；归一化使剩下的误差在尾部也带着正确的指数。

## 28.1 保持指数不变的坐标

设 $a>0,\ x>0$，定义
$$
 P(a,x)=\frac1{\Gamma(a)}\int_0^x t^{a-1}e^{-t}\,dt,\qquad
 Q(a,x)=\frac1{\Gamma(a)}\int_x^\infty t^{a-1}e^{-t}\,dt .
$$
它们分别是形状参数为 $a$、尺度为一的 Gamma 分布的下、上尾，且 $P+Q=1$。记
$$
 \lambda=x/a,\qquad I(u)=u-1-\log u,\qquad
 \eta(u)=\operatorname{sgn}(u-1)\sqrt{2I(u)},\qquad
 G_a=\frac{\Gamma(a)}{\sqrt{2\pi}\,a^{a-1/2}e^{-a}} .
 \tag{28.1}
$$
这里先用 $t=au$，再把 $u$ 换成 $v=\eta(u)$；这样原变量的偏离信息通过 $I(u)$ 完整保留。

**引理 28.1（精确归一化）。** 映射 $u\mapsto \eta(u)$ 是从 $(0,\infty)$ 到 $\mathbb R$ 的光滑递增双射。记其逆为 $u(v)$，令
$$
 f(v)=\frac{v}{u(v)-1},\quad f(0)=1,\qquad
 w_a(v)=\sqrt{\frac{a}{2\pi}}e^{-av^2/2}.
$$
有
$$
 G_a=\int_{\mathbb R} f(v)w_a(v)\,dv,\qquad
 Q(a,a\lambda)=G_a^{-1}\int_{\eta(\lambda)}^\infty f(v)w_a(v)\,dv .
 \tag{28.2}
$$

**证明。** $I'(u)=(u-1)/u$，$I(1)=0$，在两端趋于无穷。保留符号后，$\eta$ 严格递增，在 $u\ne1$ 时导数为 $(u-1)/(u\eta(u))>0$。由对数 Taylor 展开，$\eta(u)=(u-1)[1-(u-1)/3+O((u-1)^2)]$ 在 $u=1$ 处光滑，导数为一。代换 $t=au$ 把密度积分的未归一化部分变成 $a^a e^{-a}e^{-aI(u)}\,du/u$，而 $du/u=f(v)\,dv$，所以两个积分给出所写等式。$\square$

## 28.2 归一化消去一个会污染尾部的常数

记 $\phi(s)=(2\pi)^{-1/2}e^{-s^2/2}$、$\overline\Phi(s)=\int_s^\infty\phi(t)\,dt$，以及
$$
 g(v)=\frac{f(v)-1}{v}=\frac{1}{u(v)-1}-\frac{1}{v}\quad(v\ne0),
 \qquad g(0)=-\frac13 .
 \tag{28.3}
$$
两项分别在零点发散，但其差光滑。计算中不应把两个很大的数硬相减；零点旁用 Taylor 式即可。

**定理 28.2（带指数因子的统一余项）。** 当 $a\to\infty$，对所有 $\lambda>0$，令 $\eta=\eta(\lambda)$，有
$$
 Q(a,a\lambda)=
 \overline\Phi(\sqrt a\,\eta)
   +\frac{e^{-a\eta^2/2}}{\sqrt{2\pi a}}g(\eta)
   +O\!\left(a^{-3/2}e^{-a\eta^2/2}\right).
 \tag{28.4}
$$
余项常数与 $\lambda$ 无关。对下尾取互补形式，即正态下尾减去同一个校正项；这里说的是数学恒等关系，不建议在机器中拿一减去接近一的概率。

**证明。** 写 $s=u-1$，由 $I(1+s)=s^2/2-s^3/3+s^4/4+O(s^5)$ 作反演，得 $s=v+v^2/3+v^3/36+O(v^4)$，所以
$$
 f(v)=1-v/3+v^2/12+O(v^3),\qquad g(v)=-1/3+v/12+O(v^2).
$$
需要一个全轴界：$g,g',g''$ 都有界。零点附近由解析反演得出；正无穷处 $u$ 与 $v^2$ 同阶，负无穷处由 $u=\exp(u-1-v^2/2)$ 得 $u=O(e^{-v^2/2})$。对 $u'=vu/(u-1)$ 再微分，给出 $u''=u/(u-1)-v^2u/(u-1)^3$；代入 (28.3) 的导数即可：正端 $u'=O(v),u''=O(1)$，负端二者至多分别是 $O(|v|u),O((1+v^2)u)$。这也保证分部积分的无穷远边界项为零。

用 $f=1+vg$、$vw_a=-w_a'/a$ 分部积分。以 $R=\overline\Phi(\sqrt a\,\eta)$、$m_a=\int g'w_a$ 简写，由全轴积分先得到 $G_a=1+m_a/a=1+O(a^{-1})$。再以同一个归一化常数消去尾积分中的 $R$，得到
$$
 Q-R=\frac{g(\eta)w_a(\eta)}{aG_a}
       +\frac{\int_\eta^\infty g'(v)w_a(v)\,dv-Rm_a}{aG_a}.
 \tag{28.5}
$$
第二项分子中可以把 $g'$ 都换成 $h(v)=g'(v)-g'(0)$，且 $|h(v)|\le M|v|$。当 $\eta\ge0$，第一段积分绝对值至多 $M e^{-a\eta^2/2}/\sqrt{2\pi a}$；另一项也有同阶界，因为 $\int |v|w_a=O(a^{-1/2})$ 且 $R\le e^{-a\eta^2/2}/2$（把高斯尾移到以零为起点即可）。当 $\eta<0$，把分子改写成左段积分的负值加上 $(1-R)$ 倍全轴积分，用同样估计。最后以一替换 (28.5) 第一项里的 $G_a^{-1}$，另增相同阶的误差。$\square$

同类统一展开及更高阶系数参看 [Temme 的原始论文](https://ir.cwi.nl/pub/10713/10713D.pdf)。这里特意利用全轴归一化：如果只对截断积分做一个局部 Taylor 展开，得到的小绝对误差并不能辨出远处的指数小尾部。

## 28.3 近、远两条读法

**推论 28.3（中心窗与固定比例尾部）。** 对有界的 $s$，有
$$
 Q(a,a+s\sqrt a)=
 \overline\Phi(s)+\frac{s^2-1}{3\sqrt a}\phi(s)+O(a^{-1}).
 \tag{28.6}
$$
对 $\lambda>1$，固定紧区间内的上尾为
$$
 Q(a,a\lambda)=
 \frac{e^{-aI(\lambda)}}{\sqrt{2\pi a}(\lambda-1)}
        \left[1+O(a^{-1})\right],
 \tag{28.7}
$$
而在 $0<\lambda<1$ 的固定紧区间内，下尾 $P(a,a\lambda)$ 的对应式把分母改为 $\sqrt{2\pi a}(1-\lambda)$。

**证明。** 中心窗中 $\sqrt a\,\eta(1+s/\sqrt a)=s-s^2/(3\sqrt a)+O(a^{-1})$，在 (28.4) 里对正态尾展开一次，再加入 $g(0)$。固定右侧由 Gaussian 尾的一次分部积分得到 $R=e^{-a\eta^2/2}(1/\eta+O(a^{-1}))/\sqrt{2\pi a}$；结合 $1/\eta+g(\eta)=1/(\lambda-1)$。固定左侧取下尾，对称 Gaussian 尾的系数为 $-1/\eta$，再减去 $g(\eta)$。紧区间和 $\lambda=1$ 保持距离，保证这些除法统一。$\square$

所以中心窗中的偏差可用正态密度乘一个偏度修正写出；固定比例的尾部则要先保住 $I(\lambda)$，连前置常数也不是简单地用 $|\eta|^{-1}$。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1** 不用 Stirling 公式，从 (28.2) 与 $g'$ 有界证明 $G_a=1+O(a^{-1})$。再用 $g'(0)=1/12$ 与 $g''$ 有界推得下一项，写出可保证的余项阶。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2** 对 $x=a$，计算 $Q(a,a)$ 到 $a^{-1/2}$ 阶，并判断形状参数充分大时，平均值左边还是右边的概率更大。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3** 直接由 Gamma 积分推出尺度为一的 Gamma 变量 $X$ 满足 $\mathbb E e^{tX}=(1-t)^{-a}$（$t<1$）。分别对 $\lambda>1$、$0<\lambda<1$ 证明相应尾概率的 Chernoff 上界 $e^{-aI(\lambda)}$；指出它漏掉了 (28.7) 中的什么信息。

</div>

<div data-mb-exercise="ch28-ex04">

**28.4** 计算 $\lambda=2$ 时的 $I(\lambda)$，比较 $\overline\Phi(\sqrt a)$ 与 $Q(a,2a)$ 的指数速率。由此说明在固定比例尾部用 $s=(x-a)/\sqrt a$ 代替 $\sqrt a\,\eta$ 的风险。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5** 设 $\lambda$ 限制在正实轴上的固定紧区间，允许 $\lambda$ 穿过一。证明 (28.4) 对由截点方向选出的尾部也是相对 $O(a^{-1})$ 的近似：在 $\eta\ge0$ 取上尾，在 $\eta\le0$ 取下尾。提示：在距端点不超过 $[\sqrt a(1+\sqrt a|\eta|)]^{-1}$ 的一段内给密度下界。

</div>

[本章习题解答](SOLUTIONS.md#第二十八章)
