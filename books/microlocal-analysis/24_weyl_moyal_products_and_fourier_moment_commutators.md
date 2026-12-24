# 第二十四章　两次中点量子化怎样合成，交换次序留下多大的余项

第二十、二十一章在可精确计算的线性变换和简谐振子中建立了相空间换坐标的协变关系；第二十二章又将中点量子化写成相空间平面波的酉算子平均。真正的一般符号不是单个平面波，而是许多相空间频率的叠加。两个量子化的乘积里究竟哪一部分是普通的符号相乘，哪一部分反映位置与频率的不可交换次序？如果只知道符号的若干 Fourier 矩有限，能否直接给余项一个算子范数界而不是形式上的无穷展开？本章用平移与调制的确切乘法规则回答这些问题，也为下一章的一般有界 Hamilton 流提供可逐项验证的交换子估计。

## 24.1 有限测度表示与 Weyl 平面波

沿用第二十二章的尺度 $h>0$；位置 $x\in\mathbb R^d$，相空间点记为 $z=(x,\xi)\in\mathbb R^{2d}$。对于相空间频率 $k=(\alpha,\beta)\in\mathbb R^{2d}$，定义
$$
 (V_h(k)u)(x)=e^{i\alpha\cdot(x+h\beta/2)}u(x+h\beta).
$$
此算子保持 $L^2$ 范数，是由平移与模为一的相位乘法构成的酉算子，且对固定 $u\in L^2$，$V_h(k)u$ 随 $k$ 强连续。第二十二章已经从中点核核对过它就是相空间平面波 $e^{ik\cdot z}$ 对应的算子。

若 $\nu$ 是 $\mathbb R^{2d}$ 上的有限复 Borel 测度，令
$$
 a(z)=\int e^{ik\cdot z}\,d\nu(k),\qquad
 M_m(a)=\int |k|^m\,d|\nu|(k)\quad(m\ge0).
$$
其中 $M_0(a)=|\nu|(\mathbb R^{2d})$，$|k|^0$ 按常数一解释。这个表示允许常函数、三角函数和一般 Fourier 可积的符号；测度在 Fourier 变换的唯一性下由 $a$ 唯一确定（可测试 Schwartz 函数，再以稠密性决定有限测度）。当 $a$ 是 Schwartz 函数，
$$
 d\nu(k)=(2\pi)^{-2d}\widehat a(k)\,dk,\qquad
 \widehat a(k)=\int e^{-ik\cdot z}a(z)\,dz .
$$
于是这一族上的矩与第二十二章的 Fourier 积分估计一致。

**定义 24.1。** 对有限测度表示的符号，令
$$
 A_h(a)u=\int V_h(k)u\,d\nu(k).
$$
此处积分对每个 $L^2$ 向量定义，利用强连续性、有限总变差和 $\|V_h(k)u\|_2=\|u\|_2$ 即可；不假设参数 $k$ 关于算子范数连续。对于 Schwartz 符号，这一算子就是 $\operatorname{Op}_h^w(a)$。特别有 $\|A_h(a)\|\le M_0(a)$。

定义双线性斜对称式
$$
 \sigma(k,l)=\beta\cdot\alpha'-\alpha\cdot\beta',
 \qquad l=(\alpha',\beta').
$$
它满足 $\sigma(l,k)=-\sigma(k,l)$ 与 $|\sigma(k,l)|\le|k||l|$，后一个估计是将平面频率的两个分量互换并改变一组符号后应用 Cauchy–Schwarz。

**命题 24.2（平面波群律）。** 有精确乘法与共轭关系
$$
 V_h(k)V_h(l)=e^{ih\sigma(k,l)/2}V_h(k+l),
 \qquad V_h(k)^*=V_h(-k).
$$

**证明。** 左端作用在 $u$ 上得到
$$
 \begin{aligned}
 &(V_h(k)V_h(l)u)(x)\\
 &=e^{i\alpha\cdot(x+h\beta/2)}
   e^{i\alpha'\cdot(x+h\beta+h\beta'/2)}
     u(x+h\beta+h\beta').
 \end{aligned}
$$
而 $V_h(k+l)$ 的相位为
$(\alpha+\alpha')\cdot(x+h(\beta+\beta')/2)$，二者之差为 $h(\alpha'\cdot\beta-\alpha\cdot\beta')/2$。这证明第一式。令 $l=-k$ 时相位差为零，乘积为恒等，由酉性得到第二式。证毕。

在一维，先让符号仅依赖位置，后让它仅依赖动量，就已有一个常数相位差。这样看来交换困难不是来自把平移或调制各自实现得不够精确，而是来自两者的相互作用。

## 24.2 带相位的卷积与真正的算子乘积

**定理 24.3（Weyl–Moyal 乘积）。** 设 $a,b$ 分别由有限复测度 $\nu,\lambda$ 表示。定义复测度 $\nu\#_h\lambda$ 为测度
$e^{ih\sigma(k,l)/2}d\nu(k)d\lambda(l)$ 在加法映射 $(k,l)\mapsto k+l$ 下的推前，令 $a\#_h b$ 为其 Fourier 表示：
$$
 (a\#_h b)(z)=
 \iint e^{i(k+l)\cdot z}e^{ih\sigma(k,l)/2}\,d\nu(k)d\lambda(l).
$$
则
$$
 A_h(a)A_h(b)=A_h(a\#_h b),\qquad
 M_0(a\#_h b)\le M_0(a)M_0(b).
$$
这一乘积具有结合律，常数一为单位元，且
$$
 A_h(a)^*=A_h(\overline a),\qquad
 \overline{a\#_h b}=\overline b\#_h\overline a .
$$

**证明。** 两次算子积分的配对被可积常数 $\|u\|_2\|v\|_2$ 控制，故 Fubini 定理和命题 24.2 给出
$$
 A_h(a)A_h(b)u
 =\iint e^{ih\sigma(k,l)/2}V_h(k+l)u\,d\nu(k)d\lambda(l).
$$
按加法映射推前就是定义中的新算子；相位模为一且推前不增加总变差，所以得到范数界。三重积两种括号的相位指数分别为
$$
 \sigma(k,l)+\sigma(k+l,m),\qquad
 \sigma(l,m)+\sigma(k,l+m),
$$
由双线性二者同为 $\sigma(k,l)+\sigma(k,m)+\sigma(l,m)$。Fubini 因此直接给结合律；不需要预先假设量子化映射为单射。常数一对应零点处的单位点质量，相位为零。伴随使用 $V_h(k)^*=V_h(-k)$ 和复共轭；普通复共轭同样反射频率并共轭系数。共轭后相位变号，交换两频率后恢复正号，给最后一个等式。证毕。

当 $h=0$ 时，符号端的乘积成为普通乘积 $ab$。然而在 $h>0$ 时，相位可能累积；即便所有符号本身没有不光滑问题，两次排序也可以产生非零差。

对于 $m\ge1$，若两个符号的 $m$ 阶矩均有限，则
$$
 M_m(a\#_h b)
 \le 2^{m-1}\bigl(M_m(a)M_0(b)+M_0(a)M_m(b)\bigr).
$$
这是推前测度的变差不等式与 $|k+l|^m\le 2^{m-1}(|k|^m+|l|^m)$ 的直接结果，它保证在固定有限矩阶内计算仍然封闭。

## 24.3 交换子首项的三阶误差

采用与经典 Hamilton 流方向一致的 Poisson 括号
$$
 \{a,b\}
 =\partial_\xi a\cdot\partial_x b
  -\partial_x a\cdot\partial_\xi b .
$$
当一阶 Fourier 矩有限时，可按主导收敛逐项求导，故 $\{a,b\}$ 由有限测度表示，其频率乘积的系数是 $-\sigma(k,l)$：
$$
 \{a,b\}(z)
 =-\iint \sigma(k,l)e^{i(k+l)\cdot z}\,d\nu(k)d\lambda(l) .
$$
因此符号括号的零阶矩至多为 $M_1(a)M_1(b)$。负号来自两次 Fourier 求导中的因子 $i^2=-1$。

**定理 24.4（乘积、反交换与交换子的量化界）。** 若 $M_2(a),M_2(b)<\infty$，则
$$
 \begin{aligned}
 \|A_h(a)A_h(b)-A_h(ab-\tfrac{ih}{2}\{a,b\})\|
 &\le\frac{h^2}{8}M_2(a)M_2(b),\\
 \left\|\tfrac12(A_h(a)A_h(b)+A_h(b)A_h(a))-A_h(ab)\right\|
 &\le\frac{h^2}{8}M_2(a)M_2(b).
 \end{aligned}
$$
若 $M_3(a),M_3(b)<\infty$，其中 $[A,B]=AB-BA$，则
$$
 \left\|\frac{i}{h}[A_h(a),A_h(b)]-A_h(\{a,b\})\right\|
 \le\frac{h^2}{24}M_3(a)M_3(b).
$$
另有不依赖高阶矩的普通首项界
$$
 \|A_h(a)A_h(b)-A_h(ab)\|\le\frac h2 M_1(a)M_1(b)
$$
（当右端有限）。

**证明。** 记 $t=h\sigma(k,l)/2$。在 Fourier 频率双积分中，乘积相对普通乘积的额外因子为 $e^{it}$；一次 Taylor 展开给 $|e^{it}-1-it|\le t^2/2$（从二阶导数的积分余项即可得到这一全实轴的界）。乘积的一阶因子 $it$ 对应的是符号 $-ih\{a,b\}/2$。以 $k+l$ 的酉算子范数为一并应用 $|\sigma|\le|k||l|$，就得第一式；只用 $|e^{it}-1|\le|t|$ 得普通首项界。

交换两项时相位变为 $e^{-it}$，故对称平均的因子为 $\cos t$，用 $|1-\cos t|\le t^2/2$ 得第二式。交换子的因子是 $2i\sin t$，再乘 $i/h$ 为 $-2\sin t/h$；而 Poisson 括号的因子是 $-\sigma(k,l)=-2t/h$。用正弦余项
$$
 |\sin t-t|\le |t|^3/6
$$
得到
$$
 \frac2h|\sin t-t|
 \le\frac{h^2}{24}|\sigma(k,l)|^3.
$$
取总变差积分，再以两份三阶矩作上界，正是所需结果。各界均在全实轴成立，不要求先截去大频率，所以余项不是一个未说明收敛性的形式幂级数。证毕。

这里交换子乘 $i/h$ 后仍比单纯的首项乘积多出一阶精度：偶次项在反交换中彼此抵消。若使用不同的 Poisson 括号约定，交换子前的符号也要相应改变，不能只更换其中一个约定。

## 24.4 一个直接核验的非交换例子

设 $d=1$，取 $a=e^{ix}$ 与 $b=e^{i\xi}$。则 $k=(1,0),l=(0,1)$，$\sigma(k,l)=-1$。因此
$$
 \begin{aligned}
 A_h(a)A_h(b)&=e^{-ih/2}V_h(1,1),\\
 A_h(b)A_h(a)&=e^{ih/2}V_h(1,1),\\
 \{a,b\}&=e^{i(x+\xi)} .
 \end{aligned}
$$
定理 24.4 的交换子差恰为
$$
 \left(\frac{2\sin(h/2)}h-1\right)V_h(1,1).
$$
因 $V_h(1,1)$ 酉，其范数差是标量系数的绝对值。又
$$
 \lim_{h\downarrow0}\frac{|2\sin(h/2)/h-1|}{h^2}=\frac1{24}.
$$
此例的两个三阶矩均为一，因而误差常数 $1/24$ 在这类有限测度符号的普适界中不能改小。这里的锐性是关于算子范数估计的常数，不是声称每个光滑紧支撑符号都达到同一误差。

扩展阅读可见 L. C. Evans 与 M. Zworski 的 [Lectures on Semiclassical Analysis](https://math.mit.edu/~vwg/semiclassicalEvansZworski.pdf) 中的 Weyl 合成及半经典分析章节。有限测度的写法让本章能够不用一般符号类的有界性定理，直接控制算子积。

## 习题

<div data-mb-exercise="ch24-ex01">

**24.1** 在一维取 $k=(2,1),l=(-1,3)$。计算 $V_h(k)V_h(l)$ 的相位、交换次序后的相位及交换子，并核对它们的逆算子。

</div>

<div data-mb-exercise="ch24-ex02">

**24.2** 证明任意有限测度符号 $a$，如果 $M_1(a)<\infty$，则 $\|\nabla_z a\|_\infty\le M_1(a)$（向量范数用欧氏范数）。对 $a=\cos(3x+4\xi)$ 算出 $M_0,M_1,M_3$ 并核对梯度界是否为等号。

</div>

<div data-mb-exercise="ch24-ex03">

**24.3** 在一维取 $a=\cos x,b=\cos\xi$。证明缩放交换子等于一个标量乘以 $A_h(-\sin x\sin\xi)$，求该标量及与 Poisson 括号读数的差的二阶上界。

</div>

<div data-mb-exercise="ch24-ex04">

**24.4** 在一维相空间取 $a(z)=e^{-|z|^2/2}$。求 $M_0,M_1,M_2,M_3$，并对第二个具有同样四个 Fourier 矩的符号给出定理 24.4 中乘积二阶界和交换子三阶矩界的显式系数。

</div>

<div data-mb-exercise="ch24-ex05">

**24.5** 令 $k,l,m$ 为三个实相空间频率。直接计算三个平面波按任意两个括号顺序量子化相乘的公共相位。若交换最前两个频率，求新乘积与原乘积的标量比，并说明何时恰好不变。

</div>

[本章习题解答](SOLUTIONS.md#第二十四章)
