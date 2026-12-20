# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 总猜无点时，有点的 $K$ 次全错，经验误差为 $K/4$。总猜有点时，经验误差为 $(4-K)/4$。两条规则的总体风险都是 $1/2$，所以两条规则的绝对偏差逐样本相等，并且
$$
\Delta_4=\left|\frac K4-\frac12\right|.
$$
四次独立抽取的有点、无点序列共有 $16$ 个等可能结果。其中恰有 $k$ 次有点的序列数是 $\binom{4}{k}$，因为只需选定有点出现的位置。绝对偏差至少为 $1/4$ 对应 $K\in\{0,1,3,4\}$，严格大于 $1/4$ 只对应 $K\in\{0,4\}$。因此
$$
\Pr(\Delta_4\ge 1/4)=\frac{1+4+4+1}{16}=\frac58,
\qquad
\Pr(\Delta_4>1/4)=\frac{1+1}{16}=\frac18.
$$
两条规则的绝对偏差达到 $1/4$ 的事件其实是同一事件。交集的概率是 $5/8$，不是 $(5/8)^2$，所以它们不独立。这不妨碍使用引理 1.4。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** 题设满足定理 1.5 的固定有限族、独立同分布和共同有界区间条件。取 $m=20$、$\delta=0.05$。由于半径和 $0.2$ 都非负，可把 $r_n(0.05)\le 0.2$ 的两侧平方并整理为
$$
n\ge\frac{(b-a)^2}{2(0.2)^2}\log 800.
$$
在 $[1,3]$ 中，区间宽度是 $2$，右端为 $50\log 800\approx334.23$，向上取整得到 $335$。在 $[1,2]$ 中，宽度是 $1$，右端为 $12.5\log 800\approx83.56$，向上取整得到 $84$。这两个数是使定理给出的半径达标的最小整数，不是实际抽样任务必需的样本量下界。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 对固定的 $h$，变量 $-\ell(h,Z_i)$ 独立，取值于 $[-b,-a]$，期望为 $-R(h)$。由引理 1.3，对任一 $s>0$，
$$
\Pr(R(h)-\widehat R_n(h)\ge s)
\le \exp\left(-\frac{2ns^2}{(b-a)^2}\right).
$$
共同上界失效意味着至少有一条 $h$ 满足 $R(h)-\widehat R_n(h)>s$。由引理 1.4，失效概率至多为 $m\exp(-2ns^2/(b-a)^2)$。取
$$
s=(b-a)\sqrt{\frac{\log(m/\delta)}{2n}},
$$
这个上界恰为 $\delta$。这里只合并了每条规则的一个尾事件，因而没有定理 1.5 中的因子 $2$。在共同事件上所有规则都满足不等式，所以用同一份样本选出的规则也满足，不需要它与样本独立。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 取总体风险最小的 $h^\star$；它存在，因为 $\mathcal H$ 有限且非空。在一份满足 $\Delta_n\le r$ 的样本上，按定义 1.1，每条规则的绝对偏差都不超过 $r$。于是
$$
\begin{aligned}
R(\widetilde h)
&\le\widehat R_n(\widetilde h)+r\\
&\le\widehat R_n(h^\star)+\tau+r\\
&\le R(h^\star)+2r+\tau.
\end{aligned}
$$
第二步用了题设的近似最小性，因为经验最小值不超过 $\widehat R_n(h^\star)$。

当 $\tau=0$ 时，系数 $2$ 不能统一减小。取 $n=1$，$Z_1$ 等概率取 $0$ 或 $1$，两条规则的损失如下：
 
| 规则 | 观测为 $0$ 时的损失 | 观测为 $1$ 时的损失 |
| --- | ---: | ---: |
| $h_1$ | $1/2$ | $0$ |
| $h_2$ | $1/2$ | $1$ |

由定义 1.1，$R(h_1)=1/4$，$R(h_2)=3/4$。在 $Z_1=0$ 的样本上，两条规则经验误差都是 $1/2$，故 $\Delta_1=1/4$。若固定的平局顺序优先选 $h_2$，则所选规则确实是经验最小者，但它的总体风险比最优规则高 $1/2$，恰为 $2r$，其中 $r=1/4$。这是逐样本比较取到等号的例子，并不声称定理 1.5 的概率上界也取到等号。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 对每条固定规则 $h$，令 $E_h=\{\widetilde h=h\}$，并令
$$
B_h=\{|\widehat R_V(h)-R(h)|\ge\varepsilon\}.
$$
$E_h$ 只依赖第一批观测，$B_h$ 只依赖第二批，因此 $E_h$ 与 $B_h$ 独立。第二批有 $k$ 个独立同分布的观测，损失在 $[0,1]$ 内；定理 1.5 证明中固定一条规则的两尾界给出 $\Pr(B_h)\le 2e^{-2k\varepsilon^2}$。不同 $h$ 对应的 $E_h$ 互斥并覆盖所有结果，所以
$$
\begin{aligned}
\Pr\bigl(|\widehat R_V(\widetilde h)-R(\widetilde h)|\ge\varepsilon\bigr)
&=\sum_{h\in\mathcal H}\Pr(E_h\cap B_h)\\
&=\sum_{h\in\mathcal H}\Pr(E_h)\Pr(B_h)\\
&\le 2e^{-2k\varepsilon^2}\sum_{h\in\mathcal H}\Pr(E_h)
=2e^{-2k\varepsilon^2}.
\end{aligned}
$$
这里是在按选中各规则的概率做加权平均，权重之和为 $1$；并不要求第二批样本同时估准所有规则。若选规则时也查看第二批，$E_h$ 就可能和 $B_h$ 有关，交集概率写成乘积的那一步不再有保证。如果仍是在固定清单里选，可以改用定理 1.5 对第二批作同时控制。

</div>
