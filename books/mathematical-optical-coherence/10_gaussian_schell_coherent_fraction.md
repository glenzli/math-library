# 第十章　同样宽的光斑，可以由多少个相干模态组成

一束光的强度分布看起来像一个圆滑的高斯峰，仍可能由许多相干模态混合而成。单看亮度不能分辨这一点，因为亮度只量相干核的对角线：两个位置的振幅是否一起起伏，要看离开对角线后的核。Gaussian–Schell 模型用两个长度把这两件事分开。光斑可以保持原宽度，而相干范围缩短；其数学结果既反映在第一模态占的份额，也反映在一组模态的有效数目上。

## 10.1 一个可从随机倾斜构造的高斯核

在一条横向测量线上，取强度宽度 $s>0$、相干长度 $\ell>0$、峰值强度 $I_0>0$，定义
$$
W(x,y)=I_0
\exp\!\left[-\frac{x^2+y^2}{4s^2}\right]
\exp\!\left[-\frac{(x-y)^2}{2\ell^2}\right]. \tag{10.1}
$$
这个表达式不只是一个正值函数，也确实是一个相干核：令 $\Theta$ 是均值零、方差 $1/\ell^2$ 的实高斯量，并取随机场
$E_\Theta(x)=\sqrt{I_0}\,e^{-x^2/(4s^2)}e^{i\Theta x}$。
用高斯特征函数 $\mathbb E e^{it\Theta}=e^{-t^2/(2\ell^2)}$，得到 $\mathbb E[E_\Theta(x)\overline{E_\Theta(y)}]=W(x,y)$。所以 $s$ 固定时，调小 $\ell$ 可以改掉相干，而强度 $I(x)=W(x,x)=I_0e^{-x^2/(2s^2)}$ 完全不变。

## 10.2 不先列出所有模态，也能算出有效模态数

**命题 10.1（迹、平方迹与有效模态数）。** 对 $W$ 的正算子 $K$，令 $T=\operatorname{Tr}K=\sum_j\lambda_j$，并定义
$N_{\rm eff}=T^2/\sum_j\lambda_j^2$。有
$$
T=I_0\sqrt{2\pi}\,s,\qquad
\frac{\sum_j\lambda_j^2}{T^2}
 =\frac1{\sqrt{1+4s^2/\ell^2}},\qquad
N_{\rm eff}=\sqrt{1+4s^2/\ell^2}. \tag{10.2}
$$
这是按模态份额平方衡量集中的量，不等于把所有非零模态逐个数一遍。

**证明。** 由上一章，$T=\int I(x)\,dx$，高斯积分给第一式。$\sum_j\lambda_j^2=\iint |W(x,y)|^2\,dx\,dy$ 是 Hilbert–Schmidt 平方范数。令 $u=(x+y)/\sqrt2,\ v=(x-y)/\sqrt2$，变换的绝对 Jacobian 为一，指数变成 $-u^2/(2s^2)-v^2(1/(2s^2)+2/\ell^2)$。两个积分分开后，和 $T^2=I_0^2(2\pi)s^2$ 比较，恰得系数 $1/\sqrt{1+4s^2/\ell^2}$。若把份额写成 $p_j=\lambda_j/T$，则 $N_{\rm eff}=1/\sum_j p_j^2$，所以单模态时为一，等强的有限 $m$ 模态时为 $m$。

## 10.3 正的高斯特征模态就是第一模态

**定理 10.2（第一特征模态的占比）。** 记 $D_\ell=\sqrt{1+4s^2/\ell^2}$，则 $K$ 的最大特征值占总迹的份额是
$$
\frac{\lambda_{\max}}T=\frac{2}{1+D_\ell}. \tag{10.3}
$$
一个对应的归一化模态与 $e^{-\beta x^2}$ 成正比，其中 $\beta=D_\ell/(4s^2)$。

**证明。** 把（10.1）写成 $I_0 e^{-a(x^2+y^2)+bxy}$，其中 $a=1/(4s^2)+1/(2\ell^2)$、$b=1/\ell^2$。试用 $\psi(x)=e^{-\beta x^2}$，对 $y$ 配方得
$$
(K\psi)(x)=I_0\sqrt{\frac{\pi}{a+\beta}}\,
\exp\!\left[-\left(a-\frac{b^2}{4(a+\beta)}\right)x^2\right].
$$
令 $\beta=a-b^2/[4(a+\beta)]$，取正根得到 $\beta=\sqrt{a^2-b^2/4}=D_\ell/(4s^2)$。于是 $K\psi=\lambda\psi$，$\lambda=I_0\sqrt{\pi/(a+\beta)}$。还须验证它是最大的，而不是只找到某个特征值。对任意 $u\in L^2$，使用逐点不等式
$$
2|u(x)u(y)|
\le |u(x)|^2\frac{\psi(y)}{\psi(x)}
 +|u(y)|^2\frac{\psi(x)}{\psi(y)} .
$$
乘正且对称的 $W(x,y)$ 后用 Tonelli；右侧两项各自积分都等于 $\lambda\|u\|^2$，因为 $K\psi=\lambda\psi$。故 $\langle Ku,u\rangle\le\lambda\|u\|^2$，已找到的 $\lambda$ 就是最大值。最后 $2s^2(a+\beta)=(1+D_\ell)^2/4$，把 $\lambda$ 除以（10.2）的迹，即得（10.3）。

### 延伸阅读

[Starikov 与 Wolf：Gaussian Schell 模型场的相干模态](https://opg.optica.org/josa/abstract.cfm?uri=josa-72-7-923) 给出该模型的完整模式分解。本章未列全谱；迹、平方迹与主模已经分别提供总强度、模态集中程度和最强模态份额。

## 习题

<div data-mb-exercise="ch10-ex01">

**10.1** 解释 $\ell=2s$ 时 $N_{\rm eff}$ 和首模占比各是多少，并求主模的指数系数 $\beta$。说明为何三者不应当被当成同一个数字。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 计算归一化互相干度 $W(x,y)/\sqrt{I(x)I(y)}$，找出其模为 $1/2$ 的位置间距。两点同时远离光斑中心时，这个归一化值是否也会自动变小？

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 求 $\lambda_{\max}/T$ 在 $s/\ell\to0$ 时的首个偏离一的项，以及 $\ell/s\to0$ 时的首项。说明这两个极限中 $N_{\rm eff}$ 如何变化。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 将场通过幅度透过率 $e^{-x^2/(4t^2)}$ 的掩模，$t>0$。求输出相干核对应的 $s_{\rm out},\ell_{\rm out}$，求总强度比，并判定首模归一化份额怎样变化。特别比较 $\ell=s,\ t=s$ 时的两个份额。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 对任意一组模态份额 $p_j\ge0,\ \sum_jp_j=1$，置 $p_{\max}=\max_jp_j$ 和 $Q=\sum_jp_j^2$。证明 $Q\le p_{\max}\le\sqrt Q$，并使用（10.2）、（10.3）独立核对两界在模型中都成立。

</div>
