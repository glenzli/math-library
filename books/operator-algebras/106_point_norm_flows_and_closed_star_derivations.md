# 第一百零六章　从连续的时间演化中取出闭导子

从一个态的矩阵表达或一组幺正算子，可以定义观测量随时间变化的规律。但无限维情形有一个新的困难：每个观测量都可能连续变化，而变化率并不一定有界，甚至不一定在所有观测量上存在。把这一变化率当成普通有界矩阵来处理，会遗漏微分算子的定义域以及边界条件。在本章中，我们把时间演化定义为一族点范数连续的星自同构，从演化本身取出一个闭的稠密定义导子。还要说明为何指数衰减的时间积分能反演该导子，并以圆周上的平移说明这些结论在一个不需要物理假设的例子中如何工作。

## 106.1　点范数连续与微分定义域

设 $A$ 是复 C* 代数（允许无幺）。一族星自同构 $(\alpha_t)_{t\in\mathbb R}$ 称为点范数连续的流，如果 $\alpha_0=\mathrm{id}$、$\alpha_{t+s}=\alpha_t\alpha_s$，且对每个 $a\in A$ 有 $\lim_{t\to0}\|\alpha_t(a)-a\|=0$。自同构是等距映射，故连续性在每个时刻成立。定义

$$
\mathcal D(\delta)=\left\{a\in A:\lim_{h\to0}\frac{\alpha_h(a)-a}{h}\text{ 在 }A\text{ 的范数中存在}\right\},\qquad
\delta a=\lim_{h\to0}\frac{\alpha_h(a)-a}{h}.
$$

这里差商的参数 $h$ 始终为实数。点范数连续不是算子范数连续：前者不能直接对整个单位球上的差商取极限。

**命题 106.1（稠密的星代数定义域）。** $\mathcal D(\delta)$ 是稠密星子代数，且

$$
\delta(ab)=(\delta a)b+a\delta b,\quad
\delta(a^*)=(\delta a)^*,\quad
\delta\alpha_t(a)=\alpha_t(\delta a).
$$

若 $A$ 有幺，则 $1\in\mathcal D(\delta)$ 且 $\delta1=0$。

**证明。** 差商的线性性给出线性定义域。对 $a,b$ 均在定义域时，

$$
\frac{\alpha_h(ab)-ab}{h}
=\frac{\alpha_h(a)-a}{h}\alpha_h(b)+a\frac{\alpha_h(b)-b}{h}.
$$

两项在范数中分别收敛到相应乘积；取星与实差商可交换。流性质及 $\alpha_t$ 的有界性给出与生成元的交换关系。单位情形由 $\alpha_h(1)=1$ 得出。

为证稠密性，取 $\varphi\in C_c^\infty(\mathbb R)$，定义范数积分

$$
a_\varphi=\int_{\mathbb R}\varphi(s)\alpha_s(a)\,ds.
$$

被积函数连续且紧支撑，积分可由范数 Riemann 和构造。移项得 $\alpha_h(a_\varphi)=\int\varphi(s-h)\alpha_s(a)\,ds$，于是

$$
\delta a_\varphi=-\int_{\mathbb R}\varphi'(s)\alpha_s(a)\,ds.
$$

这里使用差商在 $L^1(\mathbb R)$ 中收敛到 $-\varphi'$，再用 $\|\alpha_s(a)\|=\|a\|$ 控制积分误差。取非负积分为一、支撑收缩到零的 $\varphi_n$，有

$$
\|a_{\varphi_n}-a\|\le \int\varphi_n(s)\|\alpha_s(a)-a\|\,ds\longrightarrow0.
$$

故定义域稠密。证毕。

## 106.2　闭性与从生成元重建轨道

**命题 106.2（积分公式与闭性）。** 对 $a\in\mathcal D(\delta)$ 及任意 $t\in\mathbb R$，有

$$
\alpha_t(a)-a=\int_0^t\alpha_s(\delta a)\,ds.
$$

$\delta$ 是闭算子。特别地，若 $a_n\in\mathcal D(\delta)$、$a_n\to a$ 且 $\delta a_n\to b$，均为范数收敛，则 $a\in\mathcal D(\delta)$ 且 $\delta a=b$。

**证明。** 轨道的导数由流性质为 $\frac d{dt}\alpha_t(a)=\alpha_t(\delta a)$，后者范数连续，故 Banach 空间微积分基本定理给出第一式，负 $t$ 的积分按方向理解。将公式用于 $a_n$，用等距性在任意固定有限区间内一致取极限，得到 $\alpha_t(a)-a=\int_0^t\alpha_s(b)\,ds$。除以 $t$ 并令 $t\to0$，右侧收敛到 $b$。证毕。

闭性不是有界性。它保证只要元素和变化率同时收敛，就没有丢掉定义域条件。当变化率发散时，闭性不提供导数存在的结论。

**命题 106.3（生成元的唯一性）。** 两个点范数连续流如果具有相同的生成算子（包括定义域），则两个流相等。

**证明。** 记两个流为 $\alpha,\beta$，公共生成元为 $\delta$。固定 $a\in\mathcal D(\delta)$ 和 $t\in\mathbb R$，函数 $s\mapsto\alpha_{t-s}(\beta_s(a))$ 可微。其导数是

$$
-\alpha_{t-s}(\delta\beta_s(a))+\alpha_{t-s}(\beta_s(\delta a))=0.
$$

为严格得到乘积式求导，可先分解差商为对固定 $\beta_s(a)$ 的 $\alpha$ 变化以及对 $\beta_s(a)$ 的变化，再以等距性、点范数连续性取极限。于是 $s=0$ 与 $s=t$ 的函数值相等，即 $\alpha_t(a)=\beta_t(a)$。利用定义域稠密性及等距性，对所有 $a$ 成立。证毕。

## 106.3　衰减积分反演变化率

**定理 106.4（实轴预解算子）。** 对任意 $\lambda>0$，定义

$$
R_\lambda^+(a)=\int_0^\infty e^{-\lambda t}\alpha_t(a)\,dt,\qquad
R_\lambda^-(a)=\int_0^\infty e^{-\lambda t}\alpha_{-t}(a)\,dt.
$$

这些不定积分在范数中收敛，$\|R_\lambda^\pm\|\le1/\lambda$，并且

$$
R_\lambda^+=(\lambda-\delta)^{-1},\qquad R_\lambda^-=(\lambda+\delta)^{-1}.
$$

逆号意思是从 $A$ 到定义域的双侧逆；定义域的单位算子与 $A$ 的单位算子应据各自的等式理解。

**证明。** 积分收敛及范数界由衰减因子和等距性得到。令 $u=R_\lambda^+a$。对任意实 $h$，换元给出

$$
\alpha_h(u)=e^{\lambda h}\int_h^\infty e^{-\lambda r}\alpha_r(a)\,dr
=e^{\lambda h}\left(u-\int_0^h e^{-\lambda r}\alpha_r(a)\,dr\right).
$$

故 $u\in\mathcal D(\delta)$，$\delta u=\lambda u-a$。这证明 $(\lambda-\delta)R_\lambda^+=I$。另一方面，对于 $b\in\mathcal D(\delta)$，

$$
\frac d{dt}\big(e^{-\lambda t}\alpha_t(b)\big)
=e^{-\lambda t}\alpha_t((\delta-\lambda)b).
$$

从零积分到无穷时末端为零，得到 $R_\lambda^+(\lambda-\delta)b=b$。反向流 $\alpha_{-t}$ 的生成元为 $-\delta$，同样证明另一式。证毕。

**推论 106.5（定义域上的增量控制）。** 对任意 $\lambda>0$ 及 $b\in\mathcal D(\delta)$，

$$
\|(\lambda\pm\delta)b\|\ge\lambda\|b\|,\qquad
\|\alpha_t(b)-b\|\le |t|\,\|\delta b\|.
$$

**证明。** 第一式是逆算子范数估计的直接结果，第二式来自积分公式。证毕。

若 $\delta b=0$，轨道恒为 $b$；反过来固定点也必在定义域中且导数为零。因此固定点代数恰是 $\ker\delta$，并且闭性保证它在 $A$ 中闭合。

## 106.4　有界的内导子与无界的平移导子

若 $H=H^*\in M(A)$ 是有界自伴乘子，则

$$
\alpha_t(a)=e^{itH}ae^{-itH},\qquad \delta a=i(Ha-aH)
$$

在所有 $A$ 上成立。幺性在乘子代数内；其左右乘仍保持 $A$。指数级数的范数可微性证明这两式，且 $\|\delta\|\le2\|H\|$。若 $A=M_n(\mathbb C)$，则更精确地

$$
\|\delta\|=\max\sigma(H)-\min\sigma(H).
$$

确实，减去谱中点的标量不改变交换子，给出上界；在 $H$ 的特征基中，最大与最小特征值间的矩阵单位有范数一并达到此界。维数一时等式两侧均为零。

反之，在 $A=C(\mathbb T)$ 上，令 $\alpha_t(f)(e^{i\theta})=f(e^{i(\theta+t)})$。每个连续函数在紧圆周上一致连续，故这是点范数连续流。

**命题 106.6（圆周平移的定义域）。** 圆周平移的生成元定义域恰由周期 $C^1$ 函数组成，且 $\delta f=f'$，导数按角变量计算。

**证明。** 对 $C^1$ 函数，微分公式及导数的一致连续性保证差商一致趋于 $f'$。反向，若差商在一致范数中趋向某个连续函数 $g$，则每个点都具有普通导数 $g(\theta)$，所以 $f$ 是 $C^1$。证毕。

取 $f_n(e^{i\theta})=e^{in\theta}$，有 $\|f_n\|=1$、$\|\delta f_n\|=|n|$，因此生成元无界。在任意小的非零 $t$ 上，不能由点范数连续性推出 $\|\alpha_t-I\|\to0$；例如取 $t_n=\pi/n$，则 $\alpha_{t_n}(f_n)=-f_n$，故 $\|\alpha_{t_n}-I\|=2$。这个例子说明定义域问题是真实出现的，而不是符号造成的。

## 习题

[查看本章题解](SOLUTIONS.md#第一百零六章)

<div data-mb-exercise="ch106-ex01">

**练习 106.1（滤波后的二阶导数）。** 证明 $a_\varphi$ 属于 $\mathcal D(\delta^k)$ 对每个整数 $k\ge1$ 成立，并写出 $\delta^k a_\varphi$。

</div>

<div data-mb-exercise="ch106-ex02">

**练习 106.2（两个预解算子之差）。** 对 $\lambda,\mu>0$，证明 $R_\lambda^+-R_\mu^+=(\mu-\lambda)R_\lambda^+R_\mu^+$，并证明它们交换。不要把 $\delta$ 直接当成定义在全空间上的有界算子。

</div>

<div data-mb-exercise="ch106-ex03">

**练习 106.3（矩阵的端点谱差）。** 令 $H=\operatorname{diag}(-2,1,4)$，计算 $\delta(E_{13})$、$R_3^+(E_{13})$ 和 $\|\delta\|$。

</div>

<div data-mb-exercise="ch106-ex04">

**练习 106.4（不光滑观测量）。** 对圆周上的函数 $f(e^{i\theta})=|\sin\theta|$，验证点范数连续并判定是否在生成元定义域。说明闭性为何不与光滑函数对它的一致逼近矛盾。

</div>

<div data-mb-exercise="ch106-ex05">

**练习 106.5（固定点的衰减平均）。** 设 $a\in A$。证明每个 $\lambda R_\lambda^+a\in\mathcal D(\delta)$，且 $\lambda R_\lambda^+a\to a$ 当 $\lambda\to\infty$。证明若 $\lambda R_\lambda^+a=a$ 对某个 $\lambda>0$ 成立，则 $a$ 为流的固定点。

</div>
