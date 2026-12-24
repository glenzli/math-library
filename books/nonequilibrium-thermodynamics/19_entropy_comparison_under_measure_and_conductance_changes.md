# 第十九章　平衡权重和跃迁电导变化后，熵衰减常数怎样比较

第十七、十八章将可逆有限链的熵衰减速率写成一个对正函数取下确界的变分常数，并在乘积链上给出精确结果。实际比较两个链时，平衡分布与边的跃迁率可能都发生变化。若直接比较归一密度，两份概率测度的归一条件并不一样。解决办法是先将熵写成一个不要求函数归一的极小化问题，再分别比较每个顶点的权重和每条边的电导。

## 19.1 齐次熵的另一种表达

取有限状态集 $E$，严格正概率分布 $\pi$。对正函数 $f:E\to(0,\infty)$，回顾第十八章的齐次熵
$$
 \operatorname{Ent}_\pi(f)=\sum_x\pi(x)f(x)\log f(x)
                          -\pi(f)\log\pi(f),\qquad
 \pi(f)=\sum_x\pi(x)f(x).
$$
对于 $z,a>0$ 定义 $D(z,a)=z\log(z/a)-z+a$，它非负，且仅在 $z=a$ 时为零，因为 $D(z,a)=a[(z/a)\log(z/a)-(z/a)+1]$，括号内是严格凸函数，最小值在一处取到。

**引理 19.1（用一个公共参照值计算熵）。** 有
$$
 \operatorname{Ent}_\pi(f)=\min_{a>0}\sum_x\pi(x)D(f(x),a) .
 \tag{19.1}
$$
唯一极小参照值为 $a=\pi(f)$。

**证明。** 设 $m=\pi(f)>0$。直接展开得到
$$
 \sum_x\pi(x)D(f(x),a)
    =\operatorname{Ent}_\pi(f)+m\log(m/a)-m+a .
$$
后一组项是 $D(m,a)$，非负且只在 $a=m$ 时为零，故得所求。这一式的关键是被求平均的函数非负。于是即使平衡权重改变，仍能比较两个未归一函数的齐次熵，而不先改变函数本身。

**推论 19.2（测度比较）。** 若另一严格正概率分布 $\nu$ 满足
$$
 m_0\pi(x)\le\nu(x)\le M_0\pi(x)\qquad(x\in E),
 \quad 0<m_0\le M_0<\infty,
$$
则
$$
 m_0\operatorname{Ent}_\pi(f)\le\operatorname{Ent}_\nu(f)
       \le M_0\operatorname{Ent}_\pi(f).
 \tag{19.2}
$$

**证明。** 对每个 $a>0$，因所有 $D(f(x),a)$ 非负，两个加权和分别有同一方向的上下倍数界；在三者上对 $a$ 取最小值，仍保持不等号。由 (19.1) 即得结论。注意在两份测度下的极小参照值往往不一样，所以不能把同一个均值强行写进两个熵的定义。

## 19.2 边电导与最优常数的比较

设参考链与目标链在同一个有限状态集上不可约且分别可逆。参考链速率 $q(x,y)$、平衡分布 $\pi$，目标链速率 $\widetilde q(x,y)$、平衡分布 $\nu$。定义对称电导 $c_{xy}=\pi(x)q(x,y)$、$\widetilde c_{xy}=\nu(x)\widetilde q(x,y)$。将熵耗散按无向边求和：
$$
 \mathcal D_c(f)=\sum_{\{x,y\}}c_{xy}[f(y)-f(x)][\log f(y)-\log f(x)].
$$
这是第十七章的 $\mathcal E(f,\log f)$，每对不同顶点只数一次，无连接边的电导为零。对每个正非常数 $f$，熵与该耗散均严格正。

根据第十八章的齐次性，参考链及目标链的修正对数 Sobolev 最优常数可分别写为
$$
 \alpha=\inf_{f>0,\ f\text{ 非常数}}\frac{\mathcal D_c(f)}{\operatorname{Ent}_\pi(f)},
 \qquad
 \widetilde\alpha=\inf_{f>0,\ f\text{ 非常数}}\frac{\mathcal D_{\widetilde c}(f)}{\operatorname{Ent}_\nu(f)} .
$$

**定理 19.3（电导与测度的联合比较）。** 若平衡测度满足 $m_0\pi(x)\le\nu(x)\le M_0\pi(x)$，且对各无向顶点对有
$$
 \ell c_{xy}\le \widetilde c_{xy}\le u c_{xy},\qquad 0<\ell\le u<\infty ,
$$
则
$$
 \frac{\ell}{M_0}\alpha\le\widetilde\alpha\le\frac u{m_0}\alpha .
 \tag{19.3}
$$
下界只需电导的下侧不等式与测度的上侧不等式；上界相反。

**证明。** 由于 $(a-b)(\log a-\log b)\ge0$，逐边比较立得 $\ell\mathcal D_c(f)\le\mathcal D_{\widetilde c}(f)\le u\mathcal D_c(f)$。同时由 (19.2) 比较两熵，且两熵正，对每个正非常数函数有
$$
 \frac{\ell}{M_0}\frac{\mathcal D_c(f)}{\operatorname{Ent}_\pi(f)}
 \le\frac{\mathcal D_{\widetilde c}(f)}{\operatorname{Ent}_\nu(f)}
 \le\frac u{m_0}\frac{\mathcal D_c(f)}{\operatorname{Ent}_\pi(f)}.
$$
两边都在同一个正非常数函数类上取下确界，即得 (19.3)。若只需要某一方向，证明中自然只需该方向使用的两个倍数条件。

结合第十七章的熵速率等价定理，$\ell\alpha/M_0$ 是目标链保证的统一指数衰减率。不应该将这个由比较得到的下界误认成目标链的最优值；有时目标链的谱隙上界还会给出更强的限制。

## 19.3 有界势能扰动的例子

若参考概率为 $\pi$，相对于它施加有限势偏移 $V:E\to\mathbb R$ 并归一，目标平衡概率为
$$
 \nu(x)=\frac{\pi(x)\exp(-V(x))}{\pi(\exp(-V))}.
$$
令势的振幅 $\operatorname{osc}(V)=\max_x V(x)-\min_x V(x)$。分母为指数项的加权平均，介于最小与最大指数项之间。因此
$$
 \exp(-\operatorname{osc}(V))\le\nu(x)/\pi(x)
              \le\exp(\operatorname{osc}(V)).
$$
若另外有目标电导 $\widetilde c_{xy}\ge \ell c_{xy}$，就从 (19.3) 取得 $\widetilde\alpha\ge\ell\exp(-\operatorname{osc}(V))\alpha$。势差只比较平衡测度，不能单凭此式断言跃迁电导必也有某下界；实际必须同时具备速率信息。

## 19.4 习题

<div data-mb-exercise="ch19-ex01">

**19.1** 若同一个可逆链所有跳率都乘正数 $s$，证明修正对数 Sobolev 常数也精确乘 $s$。用 (19.3) 与齐次变分式各证明一次。

</div>

<div data-mb-exercise="ch19-ex02">

**19.2** 在两状态上取 $\pi=(1/2,1/2)$、$\nu=(1/4,3/4)$ 以及 $f=(1,3)$。求两份熵的极小参照值，并直接写出两份熵；用 (19.2) 核对比较倍数。

</div>

<div data-mb-exercise="ch19-ex03">

**19.3** 参考链为双向速率一的对称两状态链。目标链平衡权重为 $(1/4,3/4)$，保持边电导相同。求两跳率，用定理 (19.3) 给目标常数的上下界，并用第十七章谱隙上界进一步比较。

</div>

<div data-mb-exercise="ch19-ex04">

**19.4** 对势 $V=(0,\log2)$、参考概率均匀的两状态模型，计算归一后的 $\nu$ 及实际的 $m_0,M_0$，与只用势振幅的通用倍数比较。若电导至少保持参考值的 $1/2$，两种方法各给什么熵速率下界？

</div>

<div data-mb-exercise="ch19-ex05">

**19.5** 证明保持平衡权重并增加若干边电导时，最优修正常数不会减小；但不保证严格提高。利用两个独立对称双状态因子构造一个确切的等号例子。

</div>

[查看习题解答](SOLUTIONS.md#第十九章)
