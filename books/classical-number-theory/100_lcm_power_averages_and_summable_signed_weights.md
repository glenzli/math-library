# 第一百章　最小公倍数的幂平均：带符号的公共因子仍给出正主项

最大公约数的高阶矩会被少数大公约数方向主导。最小公倍数却等于两数之积除以公约数，权重因此向小公约数倾斜。难处在于，[上一章](99_lcm_matrices_and_sign_counts.md)相应的公共因子系数并不全为正，不能把每个因子的贡献当作概率。只要先取得一个可求和的绝对上界，方阵总和仍可以给出精确主项，而且得到比单纯极限更有用的有限尺度误差。

## 100.1 一般实指数的幂和估计

对 $t>0$、实数 $X\ge1$，写 $P_t(X)=\sum_{1\le n\le X}n^t$。有
$$
 P_t(X)=\frac{X^{t+1}}{t+1}+O_t(X^t).
 \tag{100.1}
$$
令 $k=\lfloor X\rfloor$。先用递增函数 $y^t$ 得
$$
 \int_0^k y^t\,\mathrm dy\le P_t(X)\le\int_1^{k+1}y^t\,\mathrm dy .
$$
比较两端与 $X^{t+1}/(t+1)$，由平均值定理及 $|X-k|,|k+1-X|\le1$，差均由常数乘 $X^t$ 控制。还可直接用 $P_t(X)\le X^{t+1}$，因为项数至多 $X$，每项至多 $X^t$。我们约定 $0\le X<1$ 时 $P_t(X)=0$，于是该不等式在全部 $X\ge0$ 上都成立。

## 100.2 加总有符号的公共因子分解

写
$$
 R_t(N)=\sum_{1\le a,b\le N}\operatorname{lcm}(a,b)^t
 \quad(N\ge1\text{ 为整数}).
$$
用 (99.1) 的 $K_t$。由反演，$g^{-t}=\sum_{d\mid g}K_t(d)$。将其代入 $\operatorname{lcm}(a,b)^t=(ab)^t\gcd(a,b)^{-t}$，再在两重整除条件下写 $a=du,b=dv$，得到有限恒等式
$$
 R_t(N)=\sum_{d\le N}K_t(d)d^{2t}P_t(N/d)^2.
 \tag{100.2}
$$
这里 $d=1$ 的权重为一，其他权重正负不一，但存在简单上界：由 (99.1)，
$$
 |K_t(d)|=d^{-t}\prod_{p\mid d}(p^t-1)
 \le d^{-t}\left(\prod_{p\mid d}p\right)^t\le1 .
 \tag{100.3}
$$
绝对值控制只用了不同素因子的积整除 $d$，并未利用正负抵消。

**定理 100.1（最小公倍数幂和的主项）。** 对每个固定 $t>0$，
$$
 R_t(N)=
 \frac{\zeta(t+2)}{(t+1)^2\zeta(2)}\,N^{2t+2}
 +O_t\bigl(N^{2t+1}\log(2N)\bigr)
 \qquad(N\to\infty).
 \tag{100.4}
$$

**证明。** 由 (100.1) 平方，有
$$
 P_t(X)^2=\frac{X^{2t+2}}{(t+1)^2}+O_t(X^{2t+1})
 \qquad(X\ge1),
$$
其中平方后的低阶误差 $O_t(X^{2t})$ 被同一个上界吸收。代入 (100.2) 后，主项是 $N^{2t+2}(t+1)^{-2}\sum_{d\le N}K_t(d)/d^2$；误差由 (100.3) 控制在常数乘 $N^{2t+1}\sum_{d\le N}1/d$ 以内，即 $O_t(N^{2t+1}\log(2N))$。主项中的和可延至无穷，绝对尾项至多 $\sum_{d>N}1/d^2\le1/N$，这次延长只新增 $O_t(N^{2t+1})$。

最后由 $K_t(d)=\sum_{uv=d}u^{-t}\mu(v)$，按绝对收敛重排，
$$
 \sum_{d\ge1}\frac{K_t(d)}{d^2}
 =\left(\sum_{u\ge1}u^{-(t+2)}\right)
  \left(\sum_{v\ge1}\mu(v)v^{-2}\right)
 =\frac{\zeta(t+2)}{\zeta(2)} .
$$
两绝对和分别由 $\zeta(t+2)$ 和 $\zeta(2)$ 控制；最后一步见 (98.2) 的倒数恒等式的论证。代回即得结果。证毕。

## 100.3 从总和读出随机尺度

若在 $1,\ldots,N$ 中独立均匀选两个正整数 $a,b$，那么 (100.4) 表明
$$
 \mathbb E\left[\left(\frac{\operatorname{lcm}(a,b)}{N^2}\right)^t\right]
 \longrightarrow\frac{\zeta(t+2)}{(t+1)^2\zeta(2)} .
$$
因 $\operatorname{lcm}(a,b)\le ab\le N^2$，这确实是一个位于 $[0,1]$ 的量的幂矩。取 $t=1$，平均最小公倍数以 $N^2$ 为尺度，常数为 $\zeta(3)/(4\zeta(2))$。例如只看 $N=3$ 时，三行最小公倍数之和为六、十、十二，故平均为 $28/9$；除以 $N^2$ 后为 $28/81$。它不是渐近常数本身，有限和 (100.2) 与误差式 (100.4) 分别回答精确值和大范围尺度两个问题。

## 习题

<div data-mb-exercise="ch100-ex01">

用 (100.2) 计算 $R_1(3)$，并分别列出 $d=1,2,3$ 三项的正负贡献。核对它与直接列最小公倍数矩阵的结果相符。

</div>

<div data-mb-exercise="ch100-ex02">

将求和范围改为 $1\le a\le A$、$1\le b\le B$，证明当 $A,B$ 分别趋于无穷时，幂和除以 $A^{t+1}B^{t+1}$ 仍趋于 (100.4) 的主项系数。不要求两边长度之比固定；要写出统一尾项上界。

</div>

<div data-mb-exercise="ch100-ex03">

用 Möbius 互素指示证明，对固定 $t>0$，
$$
 \frac{1}{X^{2t+2}}\sum_{\substack{1\le a,b\le X\\\gcd(a,b)=1}}(ab)^t
 \longrightarrow\frac1{(t+1)^2\zeta(2)}
 \qquad(X\to\infty).
$$
指出为什么换成 $(ab)^t$ 后，公共因子 $d$ 的尾项仍能用 $d^{-2}$ 控制。

</div>

<div data-mb-exercise="ch100-ex04">

设 $Y_N=\operatorname{lcm}(a,b)/N^2$，其中 $a,b$ 独立均匀选取。求 $\lim_{N\to\infty}\operatorname{Var}(Y_N)$，并证明该值严格为正。提示：可用 Cauchy–Schwarz 比较 $\zeta(3)^2$ 与 $\zeta(2)\zeta(4)$。

</div>

<div data-mb-exercise="ch100-ex05">

对固定 $t>0$ 和正整数 $g$，仅保留 $\gcd(a,b)=g$ 的对。证明它们所贡献的最小公倍数幂和与全部幂和之比趋于 $g^{-(t+2)}/\zeta(t+2)$。特别指出互素对贡献的比例与它们在全部整数对中出现的比例是否相同。

</div>
