# 第五十章　让小部件和极端部件一起穿过固定总和

固定总和会把所有部件绑在一起，但绑住了总重量，并不意味着任意两组重数都会有可观的剩余相关。前面只把极端尾部从总重量中临时删去，得到了它的全变差转移。现在再从另一端删掉一段小部件：两组可以包含越来越多的大小，只要合起来消耗的质量仍低于总和的局部波动尺度，而且中间留着用于 Fourier 控制的连续部件段。如此便能同时看见小部件的几何波动与大部件的稀有点数，而不用把条件分拆错误地当成逐部件独立。

## 50.1 一个联合转移准则

沿用[普通分拆的几何模型](40_integer_partition_boltzmann_geometric_occupancies.md)，令 $t=\sqrt{A/n}$、$A=\pi^2/6$。把某些大小收集为一个确定的集合 $\mathcal R_t$，记观测出的整个重数表为 $\boldsymbol X_{\mathcal R_t}$，其总质量为 $T=\sum_{j\in\mathcal R_t}jX_j$，余下总质量为 $S'=S-T$。二者独立。假设：

1. 充分小的 $t$ 时，$\mathcal R_t$ 不碰 $1/t\le j\le2/t$ 的整数段；
2. $t^{3/2}\mathbb E_t T\to0$。

**定理。** 在上述条件下，整个记录 $\boldsymbol X_{\mathcal R_t}$ 的未条件分布与给定 $S=n$ 的条件分布，全变差距离趋零。

**证明。** 固定实数 $z$，在 $u=z t^{3/2}$ 时有 $|\mathbb E_t\mathrm e^{iuT}-1|\le |u|\mathbb E_tT\to0$。故 $S'$ 用原来的 $\mu(t)$ 居中时，中央特征函数与 $S$ 有相同极限。由条件 1，[总和局部极限](43_partition_local_limit_and_hardy_ramanujan_asymptotic.md)用到的模长支配在 $S'$ 上原样成立。于是当 $(k-\mu(t))t^{3/2}\to0$ 时，$\Pr_t(S'=k)\sim t^{3/2}/(2\sqrt{\pi A})$，并且对所有整数 $k$ 有 $\Pr_t(S'=k)=O(t^{3/2})$。

给定被观测的记录后，条件化于 $S=n$ 给该记录乘上概率倍率

$$
 H=\frac{\Pr_t(S'=n-T)}{\Pr_t(S=n)}.
$$

它一致有界，因为分母同样是 $t^{3/2}$ 的正常数倍。由条件 2 及 Markov 不等式，可选某个 $\eta_t\to0$，使 $\Pr_t(T t^{3/2}>\eta_t)\to0$（例如取 $(t^{3/2}\mathbb ET)^{1/2}$，若期望为零则 $T=0$）。窗口内 $(n-T-\mu(t))t^{3/2}\to0$ 一致成立；对任何反例整数序列使用截取后的局部极限，就得到窗口中 $H\to1$ 一致成立。因此 $\frac12\mathbb E_t|H-1|\to0$，即两个记录分布的全变差距离趋零。

## 50.2 同时带上小部件和极值尾部

取整数 $K_t\ge0$，使 $K_t=o(t^{-1/2})$；固定 $y_0\in\mathbb R$，令 $m_t(y_0)=\lfloor(\log(1/t)+y_0)/t\rfloor$。现在观察的集合是

$$
 \mathcal R_t=\{1,\ldots,K_t\}\ \cup\ \{j>m_t(y_0)\}.
$$

它与 $[1/t,2/t]$ 内的连续整数段终将不交。小部件的期望总质量至多 $K_t/t$，因为 $j/(\mathrm e^{tj}-1)\le1/t$；大部件的期望质量由[截尾计算](46_integer_partition_largest_part_erdos_lehner.md)为 $O(t^{-1}\log(1/t))$。相加并乘 $t^{3/2}$ 得 $o(1)$，所以联合记录可用定理转移。

在未条件化的模型中，两组使用不交的大小集合，因而完全独立。这份独立性传到条件模型里的精确说法是：任取随 $t$ 变化的事件 $A_t$（只看小部件）和 $B_t$（只看极值尾部），其**条件联合概率**与它们的**未条件概率乘积**相差 $o(1)$，且误差可对所有此类事件统一控制。这不表示均匀分拆的全部大小独立；中间那大段大小仍负责吸收固定总和的条件。

## 50.3 两类极限可以在同一张图上观察

例如对任意固定的不同正整数 $j_1,\ldots,j_b$，有 $t X_{j_i}\Longrightarrow\operatorname{Exp}(j_i)$。因为对 $a\ge0$，几何尾给 $\Pr_t(tX_{j_i}\ge a)=q^{j_i\lceil a/t\rceil}\to\mathrm e^{-j_i a}$，各项又独立。与此同时，归一化高度 $tj-\log(1/t)$ 落在互不相交的固定区间的[极端点数](47_partition_extreme_parts_poisson_and_conditioning_tv.md)趋于独立 Poisson。选 $K_t$ 至少容纳这些固定大小，就可将这两组极限联合地搬到均匀分拆下，而且极限相互独立。前者是固定大小重数的指数波动，后者是大小不断增长的稀有事件，两组不是同一种尺度。

## 习题

<div data-mb-exercise="ch50-ex01">

取 $K_t=\lfloor t^{-1/3}\rfloor$ 与任意固定 $y_0$。逐条核对观察两端记录的两个转移条件，并给出小部件期望总质量乘 $t^{3/2}$ 的上界量级。

</div>

<div data-mb-exercise="ch50-ex02">

在均匀 $n$ 分拆下，取 $t=\sqrt{A/n}$，$a,b\ge0$，求事件 $tX_1\ge a$、$tX_2\ge b$ 且最大部件不超过 $m_t(y)$ 的联合极限概率。

</div>

<div data-mb-exercise="ch50-ex03">

只观察大小 $j_t=\lfloor3/t\rfloor$ 的部件重数，证明满足联合转移定理的两个条件。给出该重数的极限分布（不需要乘 $t$）。

</div>

<div data-mb-exercise="ch50-ex04">

若条件联合记录与无条件的独立记录的全变差距离为 $\varepsilon_t$，对分别只看两端的事件 $A_t,B_t$，证明条件下的联合概率与条件边际概率乘积之差的绝对值至多 $3\varepsilon_t$。

</div>

<div data-mb-exercise="ch50-ex05">

若小部件窗口改成 $K_t=\lfloor t^{-1/2}\rfloor$，证明其期望总质量乘 $t^{3/2}$ 不趋于零。为什么这只表示不能直接用本章的准则，而不能断言条件转移必定失败？

</div>
