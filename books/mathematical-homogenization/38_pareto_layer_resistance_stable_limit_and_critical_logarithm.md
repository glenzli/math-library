# 第三十八章　极厚尾的随机热阻不再有有限均值时，等效导热率怎样失去通常的均匀化极限

前几章中的随机层热阻都有有限均值，甚至有界，因而层数越多时总热阻越接近其平均值，温度剖面也趋于直线。现在保留一维串联导热的同一个方程，只把各层热阻的分布换成一个明确定义的 Pareto 厚尾法。厚尾强到没有有限均值时，普通的调和平均仍可对每个有限样本计算，却不再趋向正的常数。本章通过 Laplace 变换和截断大数论证严格区分 $0<\alpha<1$ 与临界 $\alpha=1$ 的两种衰减尺度。

## 38.1　有限样本仍有精确的一维解

在单位区间分成 $n$ 个等长层，第 $i$ 层内的导热系数为 $a_i=B_i^{-1}$，其中 $B_i$ 独立、同分布且
$$
 \Pr(B_i>b)=
 \begin{cases}
 1,&0\le b<1,\\
 b^{-\alpha},&b\ge1,
 \end{cases}\qquad \alpha>0 .
 \tag{38.1}
$$
也就是说，$B_i$ 是单位层厚度所对应的局部热阻因子。每个有限样本的 $\min_i a_i$ 严格正，故一维稳态无体源边值问题仍有通常的弱解；但该随机模型没有对所有样本统一的严格正导热系数下界，不能直接套用原先的统一椭圆性方法。

令 $S_n=\sum_{i=1}^n B_i$，边界温度为 $u_0,u_1$，温差 $D=u_1-u_0\ne0$。由通量常数及温差的积分，有限样本的表观导热率 $\kappa_n$ 与归一化温度在网格点的值为
$$
 \kappa_n=\frac{n}{S_n},\qquad
 U_n(m/n)=\frac{u_n(m/n)-u_0}{D}
          =\frac{S_m}{S_n},\qquad 0\le m\le n ,
 \tag{38.2}
$$
其中 $S_0=0$。区间每一个层内的 $U_n$ 是两个相邻网格值之间的线性插值。此公式由第三十四章的无源一维问题直接得到，不要求 $B_i$ 在概率意义上有有限均值。

若 $\alpha>1$，尾积分给 $\mathbb EB_i=1+\int_1^\infty b^{-\alpha}db=\alpha/(\alpha-1)$。强大数定律此时使 $S_n/n\to\alpha/(\alpha-1)$ 几乎必然，从而 $\kappa_n\to(\alpha-1)/\alpha$。但当 $\alpha\le1$，同一个均值积分发散。我们需要重新寻找 $S_n$ 的正确尺度。

## 38.2　厚尾在小 Laplace 参数处出现非整数幂

令 $\phi(s)=\mathbb E e^{-sB_1}$，$s>0$。因为 $1-e^{-sB_1}=\int_0^{B_1}s e^{-st}dt$，由 Tonelli 交换期望与积分，
$$
 1-\phi(s)=s\int_0^\infty e^{-st}\Pr(B_1>t)dt
          =1-e^{-s}+s^\alpha\int_s^\infty e^{-v}v^{-\alpha}dv.
 \tag{38.3}
$$

**引理 38.1（非整数小参数阶）。** 若 $0<\alpha<1$，则
$$
 1-\phi(s)\sim c_\alpha s^\alpha,\qquad
 c_\alpha=\Gamma(1-\alpha)>0,\qquad s\downarrow0.
 \tag{38.4}
$$

**证明。** 在 (38.3) 中第一项 $1-e^{-s}=O(s)=o(s^\alpha)$。积分 $\int_0^\infty e^{-v}v^{-\alpha}dv$ 在零处可积（$\alpha<1$）、在无穷处指数衰减，等于 $\Gamma(1-\alpha)$。随 $s\downarrow0$，截断积分单调趋于这个有限正数，即得 (38.4)。证毕。

在有限均值情况下通常有 $1-\phi(s)\sim s\,\mathbb E B_1$。这里的形式改变不是选了另一个展开点，而是原本的一阶导数不再有限；$\alpha$ 次的非整数幂就是稳定律出现的尺度来源。

## 38.3　等效导热率的逆稳定极限

**定理 38.2（Pareto 厚尾的稳定尺度）。** 当 $0<\alpha<1$，有
$$
 \frac{S_n}{n^{1/\alpha}}\ \Longrightarrow\ W_\alpha,
 \qquad
 \mathbb E e^{-\lambda W_\alpha}
      =\exp[-c_\alpha\lambda^\alpha]\quad(\lambda\ge0),
 \tag{38.5}
$$
其中 $W_\alpha$ 是严格正、几乎必然有限的非退化随机变量。因此
$$
 n^{1/\alpha-1}\kappa_n\ \Longrightarrow\ W_\alpha^{-1}.
 \tag{38.6}
$$

**证明。** 由独立性和 (38.4)，对固定 $\lambda>0$，
$$
 \mathbb E e^{-\lambda n^{-1/\alpha}S_n}
  =\phi(\lambda n^{-1/\alpha})^n
  =\left(1-\frac{c_\alpha\lambda^\alpha+o(1)}{n}\right)^n
     \longrightarrow e^{-c_\alpha\lambda^\alpha}.
$$
在 $\lambda=0$ 时两边均为一。这里使用非负随机变量的 Laplace 连续性定理：若一列概率法的 Laplace 变换逐点收敛、极限在零处连续且取值一，则其概率法收敛到一个有限非负随机变量的唯一概率法。极限满足所需连续性，故得到 (38.5)。又 $e^{-c_\alpha\lambda^\alpha}\to0$ 随 $\lambda\to\infty$；对 $e^{-\lambda W_\alpha}$ 取支配收敛知 $\Pr(W_\alpha=0)=0$。此 Laplace 变换也不是常数随机变量的 $e^{-\lambda w_0}$，因 $0<\alpha<1$，所以极限非退化。由 (38.2)，左侧 (38.6) 恰是 $(S_n/n^{1/\alpha})^{-1}$，而取倒数在概率一的正值处连续，使用连续映射定理即得。证毕。

该极限是正的 $\alpha$-稳定律的一种归一化。例如取两个独立的 $W_\alpha^{(1)},W_\alpha^{(2)}$，由 Laplace 变换相乘，$W_\alpha^{(1)}+W_\alpha^{(2)}$ 与 $2^{1/\alpha}W_\alpha$ 同分布；这正体现了不同于有限方差 Gaussian 加和的尺度。

由于 $n^{1/\alpha-1}\to\infty$，(38.6) 还给 $\kappa_n\to0$ 依概率成立：有界于概率量级（紧）的缩放变量除以趋于无穷的常数即趋于零依概率。未缩放的表观系数不收敛到通常均匀化中的正值。

**命题 38.3（极限倒数的所有正阶矩）。** 对任意 $p>0$，
$$
 \mathbb E W_\alpha^{-p}
     =\frac{\Gamma(p/\alpha)}{\alpha\Gamma(p)}c_\alpha^{-p/\alpha}.
 \tag{38.7}
$$

**证明。** 对 $w>0$，Gamma 积分换元给
$w^{-p}=\Gamma(p)^{-1}\int_0^\infty\lambda^{p-1}e^{-\lambda w}d\lambda$。取 $w=W_\alpha$ 后由非负性可交换期望，代 (38.5)，再令 $v=c_\alpha\lambda^\alpha$，得
$$
 \mathbb E W_\alpha^{-p}=\frac1{\Gamma(p)}
           \int_0^\infty\lambda^{p-1}e^{-c_\alpha\lambda^\alpha}d\lambda
       =\frac{c_\alpha^{-p/\alpha}}{\alpha\Gamma(p)}
          \int_0^\infty v^{p/\alpha-1}e^{-v}dv .
$$
即所述式。证毕。

该结论计算的是极限分布的矩，并非由分布收敛直接断言 (38.6) 左侧的所有矩都收敛。后一陈述还需要矩的一致可积性等额外论证。

## 38.4　临界厚尾 $\alpha=1$ 的对数尺度

当 $\alpha=1$，(38.3) 的积分不再在零处有限，不能把 (38.4) 原样取 $\alpha=1$；此时有另一种归一化。

**定理 38.4（临界 Pareto 层的对数尺度）。** 在 (38.1) 的 $\alpha=1$ 模型中，
$$
 \frac{S_n}{n\log n}\ \longrightarrow\ 1\quad\text{依概率},\qquad
 (\log n)\kappa_n\ \longrightarrow\ 1\quad\text{依概率}.
 \tag{38.8}
$$

**证明。** 以下取 $n$ 足够大使 $\log n>1$。设 $Y_{i,n}=\min(B_i,n)$，通过尾积分，
$$
 \mathbb EY_{i,n}=1+\log n,\qquad
 \mathbb EY_{i,n}^2=1+2(n-1)\le2n .
$$
所以
$$
 \operatorname{Var}\left(\frac{\sum_i Y_{i,n}}{n\log n}\right)
 \le\frac{2}{(\log n)^2}.
$$
均值趋一，由 Chebyshev 不等式，截断和除以 $n\log n$ 趋一依概率。

还需证明截断后丢弃的部分相对于该尺度可以忽略。令 $M_n=n\log n$，由并集界 $\Pr(\max_i B_i>M_n)\le n/M_n=1/\log n\to0$。在最大值不超过 $M_n$ 的事件上，
$$
 S_n-\sum_iY_{i,n}
 =\sum_i[\min(B_i,M_n)-\min(B_i,n)].
$$
右侧非负、期望为 $n\int_n^{M_n} t^{-1}dt=n\log\log n$。故 Markov 不等式给它除以 $n\log n$ 趋零依概率；加上刚才的异常事件概率，同样结论对未截断差值成立。合并两部分即得 (38.8) 第一式。再取倒数并使用 (38.2)，得到第二式。证毕。

这个临界模型与 $\alpha<1$ 同样没有有限均值，表观导热率同样趋零，却有确定的渐近尺度常数，而非非退化的逆稳定极限。不能只凭均值是否存在来判断涨落是否消失；必须核对精确的厚尾指数及归一化方式。

## 习题

<div data-mb-exercise="ch38-ex01">

**练习 38.1。** 从 (38.1) 的尾概率求 $B_1$ 的平均值存在条件及有限时的均值。若 $\alpha=2$，求表观导热率的几乎必然极限，并判断是否能直接使用普通有限方差中心极限定理。

</div>

<div data-mb-exercise="ch38-ex02">

**练习 38.2。** 重做 (38.3) 的计算，取 $\alpha=1/2$，验证 $(1-\phi(s))/\sqrt s\to\sqrt\pi$。求 $S_n/n^2$ 的极限 Laplace 变换。

</div>

<div data-mb-exercise="ch38-ex03">

**练习 38.3。** 对 $\alpha=2/3$，写出 $\kappa_n$ 正确的缩放因子与极限倒数的均值（用 Gamma 函数表示）。解释为何不应直接从分布收敛得出未另检查的矩收敛。

</div>

<div data-mb-exercise="ch38-ex04">

**练习 38.4。** 当 $\alpha=1$，对单个 $Y=\min(B_1,n)$ 用尾积分精确计算 $\mathbb EY,\mathbb EY^2$，再给截断和相对 $n\log n$ 均值的 Chebyshev 概率界。

</div>

<div data-mb-exercise="ch38-ex05">

**练习 38.5。** 令 $W_\alpha^{(1)},W_\alpha^{(2)}$ 是两个独立同分布的 (38.5) 极限。对任意 $r_1,r_2>0$ 用 Laplace 变换确定 $r_1W_\alpha^{(1)}+r_2W_\alpha^{(2)}$ 的分布与 $W_\alpha$ 的尺度关系。

</div>
