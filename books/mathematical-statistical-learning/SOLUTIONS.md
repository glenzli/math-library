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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 解答。** 记 $r=1/\lambda$，先考虑 $z\ge 0$。在 $w\le z$ 的半线上，目标等于
$$
z-w+\frac{\lambda}{2}w^2
=z-\frac{1}{2\lambda}+\frac{\lambda}{2}(w-r)^2.
$$
在这条半线上，离 $r$ 最近的点是 $\min\{z,r\}$，所以它是半线上的唯一最小点。在 $w\ge z$ 的半线上，目标为 $w-z+\lambda w^2/2$。因为 $w\ge z\ge 0$，第一项严格递增，第二项不减，故这边的最小点是 $z$。另一边已经包含端点 $z$，所以全局最小点是 $\min\{z,r\}$。

对 $z<0$，同时将 $w$ 与 $z$ 变号不改变目标值，故 $w_{(z)}=-w_{(-z)}$。合起来，
$$
w_{(z)}=\max\{-r,\min\{z,r\}\}.
$$
特别地，当 $|z|\le r$ 时，最小点就是折点 $z$。

命题 2.4 在这里的参数界为 $2r$，因为 $L=1$ 且 $n=1$。两个输出都在 $[-r,r]$ 内，只有分别等于两个端点时距离才是 $2r$。由上式，这等价于 $z\ge r$ 且 $z'\le-r$，或 $z'\ge r$ 且 $z\le-r$。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 解答。** 设 $I$ 是发生替换的位置集合，$|I|=k$，并对 $j\in I$ 记 $h_j(w)=\ell(w,z_j')-\ell(w,z_j)$。两份目标都满足命题 2.3，而且
$$
F_T(w)-F_S(w)=\frac1n\sum_{j\in I}h_j(w).
$$
记 $\delta=\|w_S-w_T\|$。将（2.1）分别用于两份目标，再像（2.2）那样相加，得到
$$
\lambda\delta^2
\le \frac1n\sum_{j\in I}\bigl(h_j(w_S)-h_j(w_T)\bigr)
\le \frac{2Lk}{n}\delta.
$$
最后一步是因为每个 $h_j$ 都是两个 $L$-Lipschitz 函数的差，在两点之间的变化至多是 $2L\delta$。当 $\delta>0$ 时约去 $\delta$；当 $\delta=0$ 时无需相除。结果是 $\delta\le 2Lk/(\lambda n)$。对每个固定的 $z\in\mathcal Z$，损失差至多为 $L\delta$，因而至多为 $2L^2k/(\lambda n)$。当 $k=0$ 时两份目标相同，两个界都是零。

取例题 2.5 的绝对损失，令 $a>1/\lambda$，$S$ 的各项都是 $a$，而 $T$ 中恰有 $k$ 项为 $-a$、其余为 $a$。用该例题的绝对值下界，有
$$
F_T(w)\ge a-\frac{n-2k}{n}w+\frac{\lambda}{2}w^2,
$$
且在 $[-a,a]$ 内取等。右侧配方后的最小点是 $(n-2k)/(\lambda n)$，由于 $|n-2k|\le n$，它就在等号区间内，故也是 $w_T$。例题 2.5 给出 $w_S=1/\lambda$，两者相距 $2k/(\lambda n)$。在记录 $a$ 上，损失都是 $a-w$，所以损失差也恰为 $2k/(\lambda n)$。这里 $L=1$，两个界同时取等。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 解答。** 在（2.2）右边的两个 $h$ 值中同时减去 $b$，可得
$$
h(w_S)-h(w_T)
\le |h(w_S)-b|+|h(w_T)-b|
\le 2\varepsilon.
$$
因此
$$
\|w_S-w_T\|\le \sqrt{\frac{2\varepsilon}{\lambda n}},
\qquad
|\ell(w_S,z)-\ell(w_T,z)|
\le L\sqrt{\frac{2\varepsilon}{\lambda n}}
\quad(z\in\mathcal Z).
$$
第二式用了统一 Lipschitz 条件。这两项也可以分别与命题 2.4 的界取较小者。若 $\varepsilon=0$，$h$ 恒等于 $b$，新目标只比旧目标多一个与参数无关的常数 $b/n$。两个最小点相同，因而在任何同一条检验记录上的损失差都是零。

对绝对损失，$h(w)=|w-q|-|w-p|$。反三角不等式给出 $|h(w)|\le |p-q|$，所以可以取 $b=0$ 和 $\varepsilon=|p-q|$。反过来，当 $w\ge\max\{p,q\}$ 时 $h(w)=p-q$，当 $w\le\min\{p,q\}$ 时 $h(w)=q-p$。任何区间 $[b-\varepsilon,b+\varepsilon]$ 若要同时包含这两个值，其长度 $2\varepsilon$ 就至少为 $2|p-q|$。因此最小的 $\varepsilon$ 正是 $|p-q|$，也包括 $p=q$ 的情形。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 解答。** 任选 $u_0\in C$。对 $U\in\{S,T\}$，命题 2.3 证明中的下界
$$
F_U(w)\ge F_U(0)-L\|w\|+\frac{\lambda}{2}\|w\|^2
$$
仍然成立，因为目标仍定义在全空间，零点无需可行。取足够大的半径 $r$，使 $u_0$ 在闭球内，且 $\|w\|>r$ 时 $F_U(w)>F_U(u_0)$。由于 $C$ 是闭集，$C\cap\{w:\|w\|\le r\}$ 是非空闭有界集，在有限维中是紧集。连续的 $F_U$ 在该交集上取到最小值；它不大于 $F_U(u_0)$，所以也是在 $C$ 上的最小值。记一个这样的最小点为 $w_U^C$。

由命题 2.3，$F_U$ 在全空间是 $\lambda$-强凸的。对任意 $v\in C$ 和 $0<t<1$，$C$ 的凸性保证 $(1-t)w_U^C+tv\in C$，故该点的目标值不小于 $F_U(w_U^C)$。再用定义 2.2 估计线段上的值，移项除以 $t$，得到
$$
F_U(v)-F_U(w_U^C)
\ge \frac{\lambda}{2}(1-t)\|v-w_U^C\|^2.
$$
令 $t$ 从右趋近零，就得到（2.1）在 $C$ 内的版本。若 $v$ 也是最小点，左边为零，由 $\lambda>0$ 得 $v=w_U^C$，所以受限最小点唯一。闭性用在紧集上取最小值，凸性用在保证整段比较都可行。

现在记 $\delta_C=\|w_S^C-w_T^C\|$。在两份受限目标的增长不等式中交叉代入这两个点，相加如（2.2）。仍有 $F_T-F_S=h/n$，其中 $h$ 是新、旧两条记录的损失之差，所以
$$
\lambda\delta_C^2
\le \frac{h(w_S^C)-h(w_T^C)}{n}
\le \frac{2L}{n}\delta_C.
$$
若 $\delta_C>0$，相除得到 $\delta_C\le 2L/(\lambda n)$；若它为零，结论也成立。每个固定 $z$ 的损失差至多 $L\delta_C$，故仍不超过 $2L^2/(\lambda n)$。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 解答。** 对每个固定 $z$，$\ell(\cdot,z)$ 是绝对值损失乘以非负数 $|z|$，所以是凸函数。反三角不等式给出
$$
|\ell(u,z)-\ell(v,z)|\le |z|\,|u-v|.
$$
取 $u=z+1$、$v=z$，左边恰好是 $|z|$，而 $|u-v|=1$。因此任何共用的 Lipschitz 常数都必须至少等于每个 $|z|$，不可能是有限数。

零记录的损失恒为零，所以 $F_S(w)=\lambda w^2/2$，其唯一最小点为 $w_S=0$。另一个目标为
$$
F_T(w)=\frac{M}{n}|w-M|+\frac{\lambda}{2}w^2
=\frac{M}{n}\left(|w-M|+\frac{\lambda n}{2M}w^2\right).
$$
正的公因子 $M/n$ 不改变最小点。括号内满足练习 2.1 的条件，其中唯一记录为 $M>0$，正则系数为 $\lambda n/M>0$。由练习 2.1 的分段结果，
$$
w_T=\min\left\{M,\frac{M}{\lambda n}\right\}
=M\min\left\{1,\frac1{\lambda n}\right\}.
$$
所以参数差就是 $w_T$。在 $z=-1$ 上，损失为 $|w+1|$。由于 $w_T>0$，在 $w_S$ 与 $w_T$ 上的损失分别为 $1$ 和 $1+w_T$，差值也为 $w_T$。固定 $n,\lambda$ 后，$M$ 前面的系数严格为正；令 $M$ 任意增大，这两个差都可以任意大。因此，少了共用的 Lipschitz 常数，即使只在同一条固定记录上检验，也没有只依赖 $n,\lambda$ 的有限上界。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** 按定义 3.1，原来所有零分都判为 $+1$。改判后，真实标签为 $+1$ 的零分记录由对变错，每条增加 $1$；真实标签为 $-1$ 的零分记录由错变对，每条减少 $1$。其余记录不变，因此新、旧经验零一风险之差是
$$
\frac{n_+-n_-}{n},
$$
其中 $n$ 是样本总条数。定义 3.2 中的合页损失只依赖 $yf(x)$，并未使用零分的判决结果，所以经验合页风险不变。

对非零分，两种规则一致，由命题 3.3，等号恰在 $yf(x)\ge 1$ 时成立。对零分，合页损失为 $1$，而新的零一损失在且仅在 $y=+1$ 时为 $1$。因此新规则下不等式仍成立，等号恰在间隔至少为 $1$，或零分且真实标签为 $+1$ 时成立。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 若 $m_f(x,y)\le t$，由定义 3.2，合页损失至少为 $1-t>0$；若 $m_f(x,y)>t$，合页损失至少为零。因此逐点有
$$
(1-t)\mathbf 1\{m_f(x,y)\le t\}\le \ell_{\mathrm h}(f;x,y).
$$
像命题 3.6 的证明那样，对样本求平均，或对 $P$ 取非负期望，再除以 $1-t$，就分别得到所求的两个不等式。

系数不能统一减小。取只有一条可能记录 $(a,+1)$ 的总体，令 $f(a)=t$，样本也只含这条记录。此时比例和概率都是 $1$，两个合页风险都是 $1-t$，所以任何统一系数都至少为 $1/(1-t)$。若 $t=1$，在同一个总体令 $f(a)=1$，则间隔不超过 $1$ 的概率为 $1$，总体合页风险却为 $0$。任何有限系数乘以 $0$ 都盖不住这个概率。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 在 $a,b,c$ 上分别取
$$
(u(a),u(b),u(c))=(1/4,1/4,1/4),\qquad
(v(a),v(b),v(c))=(1,1,-1/4).
$$
因为三个标签都是 $+1$，间隔就是分数本身。按定义 3.1，$u$ 全部判对，$v$ 仅在 $c$ 上判错，经验零一风险分别为 $0$ 和 $1/3$。按定义 3.2，$u$ 在每条记录上的罚分都是 $3/4$，而 $v$ 的罚分为 $0,0,5/4$，所以
$$
\widehat R_{\mathrm h,S}(u)=\frac34,\qquad
\widehat R_{\mathrm h,S}(v)=\frac5{12}<\frac34.
$$
两个比较都是严格的，因而各自的最小者唯一。若总体给三条记录各 $1/3$ 的概率，定义 3.5 中的总体平均与这里的样本平均完全相同，所以结论也成立。这与命题 3.6 不矛盾：该命题比较的是同一个打分函数的两种风险，并不比较两个函数的排序。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 乘以正数不改变分数的正负，也不把零分变为非零分，所以按定义 3.1，每条记录的预测标签和零一损失都不变。

记 $m_i=y_i f(x_i)$。由定义 3.2，放大后的合页损失为 $\max\{0,1-cm_i\}$。这些项非负，故其平均为零，当且仅当每项都为零，也就是每个 $i$ 都满足 $cm_i\ge 1$。若存在这样的 $c>0$，则所有 $m_i>0$。反之，若所有 $m_i>0$，由于样本有限且非空，最小间隔 $m_*=\min_i m_i$ 存在且严格为正。取 $c\ge 1/m_*$ 就够了。因而充要条件是样本上的间隔全部严格为正；仅仅全部判对还不够，因为判对的记录也可能是零分。

在给定的总体中，$f_c(x)=cx$ 对每个 $x\in(0,1)$ 都判为正类，总体零一风险为零。由均匀分布的期望公式，
$$
R_{\mathrm h,P}(f_c)=\int_0^1\max\{0,1-cx\}\,\mathrm dx.
$$
若 $0<c\le 1$，区间内的被积函数是 $1-cx$，积分为 $1-c/2$。若 $c>1$，只有 $0<x<1/c$ 的部分对积分有贡献，故积分为
$$
\int_0^{1/c}(1-cx)\,\mathrm dx=\frac{1}{2c}.
$$
这两个值都严格为正。有限样本的论证用到了「有限多个正数有一个正的最小值」。在这个总体中，任意小的正间隔都会以正概率出现，没有同样的正下界可供选取 $c$。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 对固定的 $f$，若 $R_{j,P}(f)$ 有限，则定义 3.5 中每一项 $\ell_j(f;X_i,Y_i)$ 都有同一个有限期望 $R_{j,P}(f)$。由期望的线性性，
$$
\mathbb E_S\bigl[\widehat R_{j,S}(f)\bigr]
=\frac1n\sum_{i=1}^n\mathbb E_S\bigl[\ell_j(f;X_i,Y_i)\bigr]
=R_{j,P}(f).
$$
这一步只用了每条记录同分布，并不需要独立。

对训练得到的 $f_S$，样本里的每条记录都打 $1$ 分，真实标签又都是 $+1$，所以两种经验风险都为零（几乎处处）。记 $N_0(S)$ 为没在样本中出现过的输入数。固定这份样本后，一个新输入若出现过，两种损失都为零；若没出现过，分数为 $-1$，零一损失为 $1$，合页损失为 $2$。因此按定义 3.5，
$$
R_{01,P}(f_S)=\frac{N_0(S)}{k},\qquad
R_{\mathrm h,P}(f_S)=\frac{2N_0(S)}{k}.
$$
对任意一个指定输入，一次抽取没有抽到它的概率是 $1-1/k$。由独立性，$n$ 次都没抽到它的概率是 $(1-1/k)^n$。把 $N_0(S)$ 写成 $k$ 个「未出现」指示量之和，取期望得 $\mathbb E_S[N_0(S)]=k(1-1/k)^n$。所以
$$
\mathbb E_S[R_{01,P}(f_S)]=(1-1/k)^n,\qquad
\mathbb E_S[R_{\mathrm h,P}(f_S)]=2(1-1/k)^n.
$$
这两个期望都大于相应的经验风险的期望。前一问的等式并没有失效；这里改变的是它的条件，打分函数是在看过计算经验风险的那份样本之后才选出来的。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 不同输入只有 $1,2,4$。用 $+$、$-$ 表示标签，门槛分为四段：
$$
\begin{array}{c|c}
\tau\text{ 的范围}&(h_\tau(2),h_\tau(1),h_\tau(2),h_\tau(4),h_\tau(1))\\\hline
\tau<1&(-,-,-,-,-)\\
1\le\tau<2&(-,+,-,-,+)\\
2\le\tau<4&(+,+,+,-,+)\\
4\le\tau&(+,+,+,+,+)
\end{array}
$$
同一个输入的两个坐标总是同号，所以没有其他标记。对任意 $\mathcal H$，在每列固定观测上，将向量中所有符号同时取反是一个双射。交换后的迹数不变，取各列的最大值后增长函数不变。原来某点集有全部标法，当且仅当全体取反后仍有全部标法，故 VC 维也不变。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 若 $|E|\le d$，任意子集 $B\subseteq E$ 都可直接选为正类区域，因此 $E$ 被打散。若 $|E|=d+1$，全正标法不可能，故 VC 维恰为 $d$；$d=0$ 时类只含全负规则，也吻合。对 $m$ 个不同样本点，迹族恰是所有大小至多 $d$ 的子集，因为每个可出现的迹满足大小限制，且每个这样的子集可直接作为正类。这给出 $\sum_{j=0}^{\min(d,m)}\binom mj$ 种。无限输入集保证总能选到 $m$ 个不同点；重复点只使可用的不同点数减少，故这个数就是增长函数。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 对排序后的 $m$ 个样本点，正标连续段的个数至多 $r$：每个闭区间只能覆盖一段连续下标，取并不能创造多于所用区间数的段。反过来，对任一有 $k\le r$ 段正标的串，每段可以取首、末点为端点，所得 $k$ 个闭区间正好实现这个串。加上列首、列尾，总共有 $m+1$ 个间隙可放一段正标的起、止边界。如果恰有 $k$ 段，就要选 $2k$ 个不同的间隙；选好后按位置顺次配成 $k$ 对，段及段间的空隙皆非空。故恰有 $\binom{m+1}{2k}$ 种。约定不可能的二项系数为零，则
$$
\sum_{k=0}^r\binom{m+1}{2k}
=\sum_{k=0}^r\left(\binom m{2k}+\binom m{2k-1}\right)
=\sum_{j=0}^{\min(2r,m)}\binom mj .
$$
因此 $m=2r$ 时全部标法都能实现；在 $2r+1$ 点上把第 $1,3,\ldots,2r+1$ 个点标正，则有 $r+1$ 段，不可实现。VC 维为 $2r$，也涵盖只允许空并集的 $r=0$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 令 $e_j$ 为标准坐标向量，取点集 $\{\pm e_1,\ldots,\pm e_p\}$。任意给定一组标记，在第 $j$ 个坐标方向上，若 $-e_j$ 标正就取下端点 $-1$，否则取 $-1/2$；若 $+e_j$ 标正就取上端点 $1$，否则取 $1/2$。每段都包含 $0$，故属于别的坐标方向的点只在自己的非零坐标处决定能否入盒。这样能实现任意标记，得到下界 $2p$。

任取 $2p+1$ 个不同点，对每一坐标从这些点中分别选一个最小值及一个最大值的见证。最多选中 $2p$ 个点，故可找一个未选中的点 $z$。把其余点都标正、只把 $z$ 标负，若有盒实现该标记，则各坐标的上下端之间必须包含这些见证的值。$z$ 的每个坐标都位于对应极值之间，因此也落在盒内，矛盾。极值有平局时任取一个见证即可。故 VC 维恰为 $2p$。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 令 $m=d_1+d_2+2$。若输入不足 $m$ 个点，上界直接成立。否则在任意 $m$ 点集上，合并族的迹数至多是两个迹数之和。由定理 4.3 及 $\binom mj=\binom m{m-j}$，
$$
\sum_{j=0}^{d_1}\binom mj+\sum_{j=0}^{d_2}\binom mj
=\sum_{j=0}^{d_1}\binom mj+\sum_{j=d_1+2}^m\binom mj
=2^m-\binom m{d_1+1}<2^m .
$$
故不存在被打散的 $m$ 点集（更大的被打散集必含一个这样的 $m$ 点子集）。

取一个有 $m-1=d_1+d_2+1$ 个点的输入集。让 $\mathcal H_1$ 的正类大小至多 $d_1$，并让 $\mathcal H_2$ 的负类大小至多 $d_2$。按练习 4.2 同样的计数，第一个类打散任何至多 $d_1$ 点的集，但不能打散 $d_1+1$ 点；对第二个类整体换色再用同一论证，VC 维是 $d_2$。任一标法若正类多于 $d_1$，负类必不超过 $d_2$；其余标法已在第一类。因此合并后覆尽整个输入集的标法，达到上界。

</div>

## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解。** $a_i=0$ 的位置对和没有影响。其余 $m$ 个比特乘上各自确定的 $a_i=\pm1$ 后，仍为独立公平符号。如果正号数是 $k$，总和为 $2k-m$。因此对 $u\ge0$，精确概率为
$$
2^{-m}\sum_{\substack{0\le k\le m\\ |2k-m|>nu}}\binom mk .
$$
当 $m=0$，概率为零。对 $m>0$，指数矩由 $\prod_i\cosh(sa_i)\le e^{ms^2/2}$ 控制。用 Markov 不等式并取 $s=nu/m$，正尾概率不大于 $e^{-n^2u^2/(2m)}$；反号估计相同，故绝对值尾概率至多其两倍。$n=8,m=3,u=1/4$ 时阈值为 $2$，只有和为 $3$ 或 $-3$ 才满足严格不等式，概率是 $2/8=1/4$。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解。** 例题 5.4 已将所有实数门槛的误差精确化为有理门槛上的上确界，允许任意原子。对 $n=2000$，$\Pi_{\mathcal L}(2n)=4001$。取 $\varepsilon=1/4$，定理 5.2 的上界为 $16004e^{-125/8}<1/20$。例如 $e>5/2$，所以 $e^{125/8}>(5/2)^{15}>20\cdot16004$，最后一步可移项为整数的比较。故给定的 $95\%$ 保证成立。令指数界直接等于 $1/20$，得到的置信半径为
$$
r=\sqrt{\frac8{2000}\log(80\cdot4001)}.
$$
这是由本章增长函数估计给出的半径，不是对此问题声称的最优半径。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解。** 给定训练样本后，候选清单固定。验证观测仍是相互独立且同服从 $P$，每条候选的验证平均因此是 $[0,1]$ 损失的平均。用定理 1.5（去重后的候选数不超过 $M$），给定训练样本，所有偏差均在 $\sqrt{\log(2M/\delta)/(2n)}$ 内的概率至少为 $1-\delta$。在训练样本上取平均便得无条件保证。

反例取输入集 $\mathbb N$，损失族是 $\ell_A(z)=\mathbf 1_{\{z\notin A\}}$，其中 $A$ 取所有有限子集，故这个族可数。令 $P$ 在 $1,\ldots,20$ 上均匀，抽 $10$ 条训练观测后只选一条规则，取 $A$ 为出现过的点集。于是训练平均恒为零，而 $P\ell_A=1-|A|/20\ge1/2$。若将同一训练集拿来验证，所谓置信半径为 $\sqrt{\log8/20}<1/2$，所以超出半径的概率为 $1$，并非不超过 $1/4$。问题在于给定所选规则后，被复用的验证集不再是本来那份独立样本。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解。** 真实门槛在候选族内，按它分类不会出错，因此经验极小解的经验风险为零。门槛的模式数是 $2n+1=801$，换成损失之后也一样。取 $\varepsilon=1/10$，则 $n\varepsilon=40\ge8$，由定理 5.5，
$$
\Pr(P\widehat\ell>1/10)\le 1602\cdot 2^{-20}<1/100 .
$$
若只用 $P_n\widehat\ell=0$ 推出同一坏事件含于 $\{\Delta_n>1/10\}$，定理 5.2 的右端是 $\min\{1,3204e^{-1/2}\}=1$，没有给出非平凡保证。经验上完全无误的模式在交换时有额外结构：每个错误必须都被交换到副本，这比控制任意双侧偏差强。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解。** 对任意 $m\ge1$，构造 $m$ 条无限二进制串，让它们的前 $2^m$ 列依次列出长度 $m$ 的全部二进制标法，其余位补零。这些行是 $m$ 个输入点，任意标法由对应列的规则实现，因此 VC 维无穷。

对每个 $j$，$P\ell_j=1/2$，而 $P_n\ell_j\in[0,1]$，故 $\Delta_n\le1/2$。固定 $n$ 时，第 $j$ 列在全部 $n$ 份观测中都为 $1$ 的概率是 $2^{-n}$，且对不同 $j$，这些事件独立。前 $k$ 列中不存在这样的列的概率是 $(1-2^{-n})^k$，随 $k\to\infty$ 趋于零。因此几乎必然存在一列使 $P_n\ell_j=1$，把 $\Delta_n$ 推到 $1/2$。最后将对每个 $n$ 都有概率一的事件作可数交，仍是概率一。每条规则各自的经验平均可以很准，但同一份样本同时照顾无限多条规则是另一回事。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 定义 (6.1) 下，单函数类 $\{1\}$ 的随机和为 $(\sigma_1+\sigma_2)/2$，期望为零。若取绝对值，符号同号时得到 $1$、异号时得到 $0$，各有一半概率，所以绝对值平均为 $1/2$。对 $\{0,1\}$，上确界是 $\max(0,(\sigma_1+\sigma_2)/2)$；只有两号同为正时才等于 $1$，其余三种组合都为零，故复杂度为 $1/4$。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 给定 $s>0$，先用对数和指数的单调性，再用 Jensen 不等式：
$$
\mathbb E_\sigma\max_v\langle\sigma,v\rangle
\le \frac1s\,\mathbb E_\sigma\ln\sum_v e^{s\langle\sigma,v\rangle}
\le \frac1s\ln\sum_v\mathbb E_\sigma e^{s\langle\sigma,v\rangle}.
$$
独立符号给出指数矩 $\prod_i\cosh(sv_i)\le e^{s^2\|v\|_2^2/2}\le e^{s^2R^2/2}$。所以归一化经验复杂度至多为 $n^{-1}(\ln M/s+sR^2/2)$。当 $M>1,R>0$，取 $s=\sqrt{2\ln M}/R$ 即得所求界。当 $M=1$ 时，随机和的期望直接为零；当 $R=0$ 时，所有向量都是零，结论也成立。

在给定的两个向量上，最大值是 $\max(\sigma_1,\sigma_2)$，第三个符号不起作用。四对符号中三对给出 $+1$，一对给出 $-1$，平均为 $1/2$，除以 $3$ 得经验复杂度 $1/6$。同一大小清单的指数矩上界不必等于这个精确值。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 四条输入都是同一单位向量时，式 (6.2) 的范数项是 $|\sigma_1+\cdots+\sigma_4|$。其中和的绝对值为 $4,2,0$ 的符号组合数分别是 $2,8,6$，所以期望是 $(2\cdot4+8\cdot2)/16=3/2$，复杂度为 $(r/4)(3/2)=3r/8$。

若四条输入互相正交，则每种符号都得到范数 $\sqrt4=2$，复杂度为 $r/2$。此时才达到式 (6.2) 的上界；重复输入时存在抵消，得到更小的数。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** $\mathbb ET=\sum_i w_iPf=Pf$。换第 $i$ 份观测，$T$ 最多改变 $w_i B$。分别对 $T$ 和 $-T$ 应用 (6.4)，得对每个 $t>0$，
$$
\Pr(|T-Pf|\ge t)\le
\min\!\left\{1,\;2\exp\!\left(-\frac{2t^2}{B^2\sum_iw_i^2}\right)\right\}.
$$
由 $1=(\sum_iw_i)^2\le n\sum_iw_i^2$，$\sum_iw_i^2\ge1/n$，且等号恰在所有权重相等，即 $w_i=1/n$ 时成立。这个选择使指数界本身最小；若原式取上限 $1$ 后出现并列，也不会有更好的值。它只说明该通用界最紧的权重，不声称对每个具体分布都逐点最小化真实尾概率。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 替换一个样本点，固定符号时每条函数的归一化随机和最多改 $B/n$，取上确界与符号期望保留这个上界。故 $\widehat{\mathfrak R}_S$ 的有界差分平方和不超过 $B^2/n$，其中心为 $\mathfrak R_n$。用 (6.4) 分别管两个方向，再作并集，得到
$$
\Pr(|\widehat{\mathfrak R}_S-\mathfrak R_n|>t)
\le 2e^{-2nt^2/B^2}.
$$
取题给半径便得所求概率。若 $B=0$，两种复杂度都为零，原结论直接成立。

给定数据的半径是 $\sqrt{\ln20/400}\approx0.08654$。截掉负值后，对总体复杂度得到区间
$$
\bigl[0,\ 0.025+\sqrt{\ln20/400}\bigr],
$$
上端约为 $0.11154$，覆盖保证至少 $0.90$。这里的区间是随机抽样过程的保证，不是把总体复杂度本身当成随机变量。

</div>

## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解答。** 变换后的两个向量是 $(1,-2),(1,2)$，所以未归一化上确界为 $\sigma_1+2|\sigma_2|$。在四个符号组合上，它有两次为 $3$、两次为 $1$。式 (7.1) 左侧除以 $n=2$ 并取期望得 $1$。右侧候选是 $(1,-2),(-1,2)$，未归一化上确界为 $|\sigma_1-2\sigma_2|$，四个值同样两次为 $1$、两次为 $3$，故此处等号成立。

为显示绝对值版本的危险，取 $n=1$、$T=\{0\}$、$\varphi_1(u)=1$。它是常数函数，例如可取 Lipschitz 常数 $L_1=1$。若对和取绝对值，左侧为 $\mathbb E|\sigma_1|=1$，右侧为 $\mathbb E|\sigma_1 L_1\cdot0|=0$，不等式失败。即便 $L_1$ 取得更大，也不会修好这个例子。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解答。** 二次型为 $\sigma^\top G\sigma=2+2\rho\sigma_1\sigma_2$，其中字母 $G$ 表示题中的 Gram 矩阵。符号乘积取 $\pm1$ 各一半，所以精确经验复杂度是
$$
\frac r4\bigl(\sqrt{2+2\rho}+\sqrt{2-2\rho}\bigr).
$$
$\rho=0$ 时为 $r/\sqrt2$，$\rho=\pm1$ 时为 $r/2$。迹上界恒为 $r\sqrt{2}/2=r/\sqrt2$。若 $r>0$，欲在 Cauchy–Schwarz 的平方根平均界中取等，两个可能的平方根必须相同，即 $\rho=0$，此时也确实取等。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解答。** 先为每个门槛分配 $\delta_\gamma=0.05/3=1/60$ 的失效概率，再对三条证书用并集界。共同的置信项是 $3\sqrt{\ln60/5000}$。因 $\widehat{\mathfrak R}\le2/50=0.04$，各复杂度项上界为 $0.08/\gamma$。用题中比例替代截断损失后，三个候选上界依次为
$$
0.36+3\sqrt{\ln60/5000},\quad
0.24+3\sqrt{\ln60/5000},\quad
0.28+3\sqrt{\ln60/5000}.
$$
因此选择 $\gamma=1/2$，最小上界约为 $0.326$，在三条同时成立的事件上可以按数据选这一条。若先从未列入清单的无穷多门槛任意挑，再沿用每条 $1/60$ 的保证，就没有完成这个并集估计。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解答。** 对 $s,t\in[-B,B]$ 和固定 $|y|\le A$，
$$
|(s-y)^2-(t-y)^2|=|s-t|\,|s+t-2y|\le2(A+B)|s-t|.
$$
因此可取 Lipschitz 常数 $2(A+B)$，损失的值域包含在 $[0,(A+B)^2]$。对预先给定的可数打分类，定理 6.4 应用于带标签的平方损失类，再用 (7.1) 把它的经验复杂度控制在 $2(A+B)\widehat{\mathfrak R}_{S_X}(\mathcal F)$，得到同时对每条规则成立的界
$$
P\ell(f)\le P_n\ell(f)+
4(A+B)\widehat{\mathfrak R}_{S_X}(\mathcal F)
+3(A+B)^2\sqrt{\frac{\ln(1/\delta)}{2n}}
$$
其失效概率至多 $\delta$。对能由可数稠密子类在打分上确界和平方风险上逼近的参数族，可用正文同样的连续性论证延拓；这里并没有无条件消除可测性问题。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解答。** 因 $s>0$，$sf$ 与 $f$ 每次的正负和零分完全一致，预测不变。截断损失依赖的是 $y(sf(x))/(s\gamma)=yf(x)/\gamma$，所以经验损失和总体损失都不变。对固定符号，取上确界的打分和被乘以 $s$，故 $\widehat{\mathfrak R}_{S_X}(s\mathcal F)=s\,\widehat{\mathfrak R}_{S_X}(\mathcal F)$。在式 (7.4) 中，这个倍率恰与门槛变成 $s\gamma$ 的倍率抵消；置信项和样本数量也没有变化。故缩放后的右端与原来完全相同。要改善证书，需要改变相对于模型类的真实间隔，而不是只换分数的单位。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 题解。** 最优规则恒判一。恒判零相对它的超额损失在 $Y=1$ 时取 $1$，在 $Y=0$ 时取 $-1$。所以 $\Delta_f=2\varepsilon$、$\mathbb E g_f^2=1$，方差为 $1-4\varepsilon^2$。当 $\varepsilon\downarrow0$，后者趋于一，而对任意固定的 $\beta>0$、有限的 $B$，$B(2\varepsilon)^\beta$ 趋于零。两条规则几乎难分风险高低，却在每次样本上都给完全相反的预测，这正是方差无法和风险差一起变小的原因。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 题解。** 展开平方得到 $g_f=(f-f^\star)^2+2(f-f^\star)(f^\star-Y)$；给定 $X$ 后第二项期望为零，故 $\Delta_f=\mathbb E(f(X)-f^\star(X))^2$。另一方面
$|g_f|=|(f-f^\star)(f+f^\star-2Y)|\le2|f-f^\star|$，所以方差不超过 $\mathbb E g_f^2\le4\Delta_f$。将 $\beta=1,B=4$代入式（8.3），以概率至少 $1-\delta$ 有
$$
\Delta_{\hat f}\le \frac{28}{3n}\log(m/\delta).
$$
这里归一化没有改动平方损失，因为标签和打分都在 $[0,1]$，其最大损失本来就不超过一。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 题解。** 写 $A=\{f(X)\ne f^\star(X)\}$，$H=|2\eta(X)-1|$。由命题 8.3 中的恒等式，$\Delta_f=\mathbb E[H\mathbf1_A]$，$\mathbb Eg_f^2=\mathbb P(A)$。对 $0<t\le1$，
$$
\mathbb P(A)\le\mathbb P(H\le t)+t^{-1}\mathbb E[H\mathbf1_A]\le C t^\alpha+\Delta_f/t.
$$
若 $\Delta_f>0$，取 $t=\Delta_f^{1/(1+\alpha)}$，得 $\mathbb P(A)\le(C+1)\Delta_f^{\alpha/(1+\alpha)}$；若 $\Delta_f=0$，在原不等式令 $t\downarrow0$，得到同一结论。方差至多是这个二阶矩。故可用 $\beta=\alpha/(1+\alpha)$、$B=C+1$，式（8.3）的 $n$ 次幂为 $-(1+\alpha)/(2+\alpha)$。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 题解。** 当 $\Delta_f\ge r\ge2a$，若样本超额不超过 $a$，就有 $\Delta_f-P_n g_f\ge\Delta_f-a\ge\Delta_f/2$。仍用式（8.1）中 $b=2$，在门槛 $u=\Delta_f/2$ 上算得失败概率不超过
$$
\exp\!\left(-\frac{n\Delta_f^2}{8(B\Delta_f^\beta+\Delta_f/3)}\right)
 \le\exp\!\left(-\frac{n\Delta_f^{2-\beta}}{8(B+1/3)}\right).
$$
对可能被选中的候选用并集界，即得题中结论。取 $r$ 为 $2a$ 和 $[8(B+1/3)\log(m/\delta)/n]^{1/(2-\beta)}$ 的较大值，就以至少 $1-\delta$ 的概率控制住超额风险；优化误差不必被误当成抽样误差的一部分。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 题解。** 样本上的参考规则损失为零，候选要不输给它就必须样本损失全零。独立样本上各次的概率都为 $1-\Delta$，所以精确概率是 $(1-\Delta)^n$。当 $\Delta\ge r>0$，它至多 $e^{-nr}$；对不超过 $m$ 位这样的候选用并集界，得到 $\mathbb P(\Delta_{\hat f}\ge r)\le m e^{-nr}$。故以至少 $1-\delta$ 的概率，经验极小点的风险不超过 $\log(m/\delta)/n$，超出一时也可直接截成一。快率在这里来自独立地反复排除同一条坏规则，不需要先作一般的方差估计。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** 若 $P\hat g\ge r$，则 $s=r/P\hat g\le1$，$h=s\hat g$ 属于星形类，$P h=r$ 而 $P_n h\le sa\le a$。所以 $D_n(r)\ge (P-P_n)h\ge r-a>r/2$，和给定事件矛盾。关键步骤是在还不知道 $\hat g$ 是否处于局部类时，就把它若位于外部会产生的证据缩回边界。若直接对 $\hat g$ 使用只适用于 $Pg\le r$ 的上界，就先假设了要证明的结论。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** $XX^\top=L^2 e_J e_J^\top$，对 $J$ 取平均得到 $\Sigma=(L^2/d)I_d$，故取 $\kappa=L^2/d$ 时 $L^2/\kappa=d$。式（9.3）的右边是 $16d(2+\sqrt{2\log(1/\delta)})^2/n$。因此若要求该上界不超过 $\epsilon>0$，取
$n\ge16d(2+\sqrt{2\log(1/\delta)})^2/\epsilon$
即可，量级为 $d(1+\log(1/\delta))/\epsilon$。单条记录的范数与维数无关，也不意味着它对所有方向同时有不衰减的风险曲率；这套输入每次只观察到一条坐标方向。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** 对每组符号，最大化线性泛函 $\langle u,\sigma_1x_1+\sigma_2x_2\rangle$，由球的对偶范数，经验复杂度为 $(a/2)\mathbb E_\sigma\|\sigma_1x_1+\sigma_2x_2\|$。若正交，范数始终是 $\sqrt{2}L$，复杂度为 $aL/\sqrt2$；若完全相同，符号同向时范数为 $2L$，反向时为零，两事件各占一半，复杂度为 $aL/2$。迹上界在两种情况下都为 $(a/2)\sqrt{2L^2}=aL/\sqrt2$；只有正交情形使这里用到的 Jensen 不等式取等号。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** 取 $n=1$，$Z\in\{0,1\}$ 且 $\mathbb P(Z=1)=3/4$，令 $g(1)=1,g(0)=-1$。则 $Pg=1/2$，在 $r=1/4$ 时局部类仅有 $0$，所以 $D_n(r)=0$。但样本 $Z=0$ 的事件有概率 $1/4$，此时 $P_n g=-1$，经验极小者恰是 $g$。将类扩为包含 $s g$ 的星形集合后，$h=g/2$ 在边界，$Ph=r$ 而 $P_n h=-1/2$，所以在这个样本上新的 $D_n(r)$ 至少为 $3/4$。此时局部偏差不再小于 $r$，正确反映了远处坏候选赢得样本比赛。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 对 $v\in\ker\Sigma$，$\mathbb E(v^\top X)^2=v^\top\Sigma v=0$，故 $v^\top X=0$ 几乎必然。只取核空间的一组有限基，便可在同一个全概率事件上得 $X\perp\ker\Sigma$，即 $X\in\operatorname{ran}\Sigma$。记 $\Pi$ 为投影到其像空间的正交投影，每个 $w$ 与 $\Pi w$ 给出相同预测。投影后的参数集仍紧且凸，条件均值仍由 $\Pi w_\star$ 表示，而在像空间上二阶矩阵的最小特征值正是原矩阵最小的非零特征值。以该值作 $\kappa$ 可直接应用定理 9.3。若 $\Sigma=0$，则 $X=0$ 几乎必然，所有规则给同一个预测，超额风险恒为零，不需要除以任何特征值。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 解答。** 原集合由 $w_1^2+w_2^2\le1$ 与 $4w_1^2\le1$ 共同定义，后者完全不限制 $w_2$。此时 $a_1^2=1/4,a_2^2=1$，所以 $E_a=\{4w_1^2+w_2^2\le1\}$。方向二是协方差的零空间，沿它的线性打分平方期望为零；只剩整体参数半径对该方向有关。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 解答。** 三项贡献分别是 $\min(1,0.1)=0.1$、$\min(0.01,0.1)=0.01$、$0$，故 $S(0.1)=0.11$，上界为 $\sqrt{0.22/n}$。在 $0<r<0.01$ 时两个正谱方向都贡献 $r$、零方向仍无贡献，故 $S(r)=2r$，上界是 $2\sqrt{r/n}$。这段精确出现的是秩二，而不是最小正特征值的倒数。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 解答。** 约束是 $|w|\le1/2$，符号后的样本平均向量是 $B=\sigma_1+\sigma_2$。所以复杂度为
$\frac12\mathbb E_\sigma|\sigma_1+\sigma_2|$。两符号相同与不同各占一半，绝对和依次为 $2,0$，结果精确为 $1/2$。由二阶矩代替一阶绝对值只能给 $\frac12\sqrt{\mathbb E_\sigma B^2}=\sqrt2/2$。本题是一维，不需要再对交集与椭球额外乘上 $\sqrt2$。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 解答。** 这里 $\beta=1$，记 $K=R^2C$；对 $0<r\le K$，拆分上界为 $S(r)\le3\sqrt{Kr}$。因此要求
$\sqrt6\,K^{1/4}r^{1/4}/\sqrt n\le cr$
是充分的，等价于
$$
r\ge 6^{2/3}K^{1/3}c^{-4/3}n^{-2/3}.
$$
当其他量固定且 $n$ 足够大，所选尺度落在 $r\le K$ 内。这个计算比较的是确定的复杂度上界，并未把任何未核验的风险过程集中结论包含进来。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 解答。** 令 $e$ 为非零特征方向。$X$ 几乎必然沿 $e$，故只有 $w^{\mathsf T}e$ 影响打分。把其他坐标零掉，能达到的最大绝对坐标正是 $\min(R,\sqrt{r/s})$。签名平均沿 $e$ 的分布为 $N(0,s/n)$，所以
$$
\mathfrak R_n(R,r)
=\min(R,\sqrt{r/s})\sqrt{\frac{s}{n}}\,\mathbb E|G|
=\sqrt{\frac2{\pi n}}\min(R\sqrt{s},\sqrt r)
$$
（$G$ 为标准正态）。当 $r<R^2s$ 时，限制方向长度的决定因素改为预测半径；超过阈值后才由参数半径限制。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 解答。** 岭风险为 $0.41+0.089=0.499$。两个谱方向都非零，不加岭时偏差为零，每个方向的预测方差都是 $\sigma^2/n=0.1$，风险为 $0.2$。岭虽然把方差减小 $0.111$，却引入 $0.41$ 的平方偏差，故总风险更大。已经固定一个 $\lambda$ 后，不能只根据方差下降就保证成为更好的预测估计。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 解答。** $\lambda=1$ 时谱份额为 $9/10,1/2,0$，故有效维数为 $1.4$，方差谱和为 $(9/10)^2+(1/2)^2=1.06$。当 $\lambda\downarrow0$，每个正方向的份额趋于一，零方向恒为零，有效维数趋于二；当 $\lambda\to\infty$ 时所有份额趋于零，所以有效维数趋于零。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 解答。** $(s+\lambda)^2-4s\lambda=(s-\lambda)^2\ge0$，故 $s\lambda^2/(s+\lambda)^2\le\lambda/4$，等号恰在 $s=\lambda$。将它乘 $\theta_j^2$ 加总，若某个 $\theta_j\ne0$ 且 $s_j\ne\lambda$，就有一项严格小于上界、其余项至多相等，所以整体严格。故整体取等当且仅当 $w_*$ 只在特征值恰为 $\lambda$ 的方向上有非零成分（$w_*=0$ 也平凡取等）。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 解答。** 训练行 $(1,0)$ 给观测 $Y=0$，所以 $\widehat w_\lambda=(0,0)^{\mathsf T}$。原行预测和真实值皆零，误差为零；新行 $(0,1)$ 的预测是零，真实响应为一，平方误差为 $1$。定理计量的是原来的 $A=\operatorname{diag}(1,0)$，不会为第二方向的错误加权。新设计沿第二方向采样，恰好改变了衡量预测误差的矩阵。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 解答。** 记 $\eta=\sigma^2/n$。单方向的设计风险为
$$
L(\lambda)=\frac{s\theta^2\lambda^2+\eta s^2}{(s+\lambda)^2},\qquad
L'(\lambda)=\frac{2s^2(\theta^2\lambda-\eta)}{(s+\lambda)^3}.
$$
当 $\theta\ne0$，导数在 $\lambda=\eta/\theta^2$ 的左右从负变正，所以唯一最优点为 $\lambda_*=\sigma^2/(n\theta^2)>0$。若 $\theta=0$，导数恒负，风险随 $\lambda$ 增大趋于零，但不会在有限正参数处取得最小值。这是知道真实信号强度后的比较，不自动给出如何从数据选择该最优参数。

</div>
