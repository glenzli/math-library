# 第二十章　缺一条边时，为什么不能直接把熵耗散沿替代路径相加

上一章按同一顶点对上的电导逐边比较两个可逆链。若目标链根本缺少参考链的一条边，就需要把该边的变化分摊到一条替代路径上。对平方差，这件事靠 Cauchy–Schwarz 即可做到；但熵耗散中的函数差与对数差相乘，两个差值会集中在不同的边上，直接套用同一技巧可能失败。下面先给出明确反例，再通过平方根能量获得一种全正密度上仍成立的比较方法。

## 20.1 平方差的路径比较

保持上一章的参考电导 $c$ 和目标电导 $\widetilde c$，目标图连通。每对满足 $c_{xy}>0$ 的参考边 $e=\{x,y\}$，选定一条路径 $\gamma_e$，在目标图的正电导边上连接 $x,y$，长度（边数）记为 $|\gamma_e|$。可以取无重复顶点的路径。定义拥塞常数
$$
 B=\max_{\widetilde c_h>0}\frac1{\widetilde c_h}
          \sum_{e:\ h\in\gamma_e}c_e|\gamma_e|.
 \tag{20.1}
$$
这里 $h$ 是目标图边，参考链不可约保证至少有一条参考边，因此 $B>0$；有限性保证它有限。

**定理 20.1（平方能量比较）。** 对所有实函数 $g$，
$$
 \mathcal E_c(g,g)\le B\mathcal E_{\widetilde c}(g,g).
 \tag{20.2}
$$

**证明。** 将参考边的端点差写成替代路径上沿途有向差值的和。Cauchy–Schwarz 给
$$
 [g(x)-g(y)]^2\le |\gamma_e|\sum_{h\in\gamma_e}(\nabla_h g)^2 .
$$
在这里 $\nabla_hg$ 可按任意方向定义，因为右边平方与方向无关。乘以 $c_e$ 后对所有参考边求和，把有限求和次序交换，目标边 $h$ 上的平方差系数就是 (20.1) 分子。最多为 $B\widetilde c_h$，因而得到 (20.2)。

## 20.2 对数差会让原来的局部交换失效

记 $\Phi(a,b)=(a-b)(\log a-\log b)$（$a,b>0$）。

**反例 20.2（两段路径无统一比值）。** 不存在有限常数 $C$，使任意正数 $a,b,c$ 都满足
$$
 \Phi(a,c)\le C[\Phi(a,b)+\Phi(b,c)] .
 \tag{20.3}
$$

**证明。** 取 $M>2$、$a=1,b=1/M,c=\exp(-M)$。三者为严格递减的正数。直接计算，
$$
 \begin{aligned}
 \Phi(a,c)&=M(1-\exp(-M)),\\
 \Phi(a,b)&=(1-1/M)\log M\le\log M,\\
 \Phi(b,c)&=(1/M-\exp(-M))(M-\log M)\le1 .
 \end{aligned}
$$
比值至少为 $M(1-\exp(-M))/(1+\log M)$，随 $M\to\infty$ 发散。因此 (20.3) 不成立。即使要求三个状态上的密度归一，也不改变比值，因为 $\Phi(sa,sb)=s\Phi(a,b)$（$s>0$）。若以三点完全图为参考链、二边路径为目标链，取均匀平衡概率及单位参考和目标电导，参考耗散就包含不能被两段耗散统一控制的长边项。这是两个连通可逆链之间的反例，而非由缺乏不可约性造成。

在额外已知密度值有上下界时，可以恢复一个有限路径比较。

**命题 20.3（有界密度动态范围下的路径比较）。** 若对当前函数有 $0<m\le f(x)\le M<\infty$，则
$$
 \mathcal D_c(f)\le B\frac M m\mathcal D_{\widetilde c}(f).
 \tag{20.4}
$$

**证明。** 对 $a,b\in[m,M]$ 由对数的积分差商得到
$$
 \frac{(a-b)^2}{M}\le\Phi(a,b)\le\frac{(a-b)^2}{m}.
$$
先用上界将参考耗散转成参考平方能量，再用 (20.2)，最后用下界将目标平方能量转回耗散，就得到 (20.4)。若初始密度严格正且有这两个界，Markov 半群的每个输出值是旧值的凸组合，所以它们在同一个链的演化中仍保持；但不能用固定的 $M/m$ 覆盖所有正归一密度。

## 20.3 用平方根能量取得全正函数的熵界

**引理 20.4（平方根差的统一下界）。** 对任意 $a,b>0$，
$$
 \Phi(a,b)\ge4(\sqrt a-\sqrt b)^2.
 \tag{20.5}
$$

**证明。** 不妨设 $a>b$，利用积分 Cauchy–Schwarz，
$$
 (a-b)(\log a-\log b)
  =\left(\int_b^a 1\,ds\right)\left(\int_b^a\frac{ds}{s}\right)
  \ge\left(\int_b^a\frac{ds}{\sqrt s}\right)^2
  =4(\sqrt a-\sqrt b)^2.
$$
相等条件要求 $s^{-1/2}$ 在非零长度区间内为常数，不能成立，故 $a\ne b$ 时严格。$a=b$ 时两边均为零。

设参考链另有一个 Gross 型对数 Sobolev 下界常数 $\beta>0$，在本章采用以下规范：
$$
 \mathcal E_c(g,g)\ge\beta\operatorname{Ent}_\pi(g^2)\qquad(g>0).
 \tag{20.6}
$$

**定理 20.5（利用平方根能量的修正熵常数比较）。** 若两链的平衡测度满足 $\nu(x)\le M_0\pi(x)$，路径拥塞为 (20.1) 的 $B$，且参考链满足 (20.6)，则目标链的修正常数满足
$$
 \widetilde\alpha\ge\frac{4\beta}{BM_0}.
 \tag{20.7}
$$

**证明。** 对任意 $f>0$，逐边用 (20.5) 得 $\mathcal D_{\widetilde c}(f)\ge4\mathcal E_{\widetilde c}(\sqrt f,\sqrt f)$；再用 (20.2) 得下界 $4\mathcal E_c(\sqrt f,\sqrt f)/B$。由 (20.6)，它至少为 $(4\beta/B)\operatorname{Ent}_\pi(f)$。最后由 (19.2) 的上侧测度比较，$\operatorname{Ent}_\pi(f)\ge\operatorname{Ent}_\nu(f)/M_0$，所以得到 (20.7)。与 (20.4) 不同，这一方法不需要预设 $f$ 的最小值，代价是需要参考链的 Gross 型常数而非单独修正常数。

参考常数至少有一个有限状态的粗界。若参考谱隙为 $\lambda>0$，$\pi_{\min}>0$，可在 (20.6) 取 $\beta=\pi_{\min}\lambda/4$：按齐次性归一 $\pi(g^2)=1$，有 $\operatorname{Ent}_\pi(g^2)\le\operatorname{Var}_\pi(g^2)$（第十七章的对数不等式），又 $g\le\pi_{\min}^{-1/2}$。对两状态值 $g(x),g(y)$，平方差之差满足 $|g(x)^2-g(y)^2|\le2\pi_{\min}^{-1/2}|g(x)-g(y)|$；用方差的两独立副本表达式得 $\operatorname{Var}_\pi(g^2)\le4\operatorname{Var}_\pi(g)/\pi_{\min}$。最后用 Poincaré 谱隙界便得到该 Gross 型下界。在较复杂图上，可再用独立途径得到更强的参考常数。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 对反例 20.2 取 $M=10$，写出三组耗散，证明把一条边分成两条时，平方差常见的系数二不能直接用于 $\Phi$。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 参考图为三点完全图，目标图为三点路径，各正电导均为一。取缺失边沿路径的替代，其余边直接对应。求 $B$，并用具体 $g$ 验证 (20.2) 在该图对上能取等。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 沿用习题20.2 的参考、目标图，若 $1/2\le f\le2$，用 (20.4) 给修正耗散的比较倍数。说明为什么不能将这个倍数直接套到所有正密度。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 用变量替换 $a=s^2,b=t^2$ 或积分法独立证明 (20.5)，并构造趋于等号的非常数正数对，说明常数四不能统一提高。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 若习题20.2 的两链均以三点均匀分布为平衡权重，计算参考谱隙，由正文粗 Gross 型常数及 (20.7) 给目标链一个相对熵统一指数衰减率。

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
