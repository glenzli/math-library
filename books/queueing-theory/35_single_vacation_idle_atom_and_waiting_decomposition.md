# 第三十五章　每次只休一次，额外等待为何有零点质量

清空后每次只休一段时间，与回来没有人就继续休，看似只差一条维护规则。在很少有新工单的时段，这个差别会把大多数新到达的等待从一段休假余寿变成零。本章沿用同一段正工作量的计算，却把没有工单时真正空闲的时间也记入周期。最后得到一个带零点质量的额外等待项，并能说明到达率变小时，两种规则为何有不同的结果。

## 35.1　一段休假之后，可能真的不用再等

沿用[第三十四章](34_repeated_vacations_and_equilibrium_residual_workload.md)的 Poisson 到达、独立正工时 $B$、$\rho=\lambda\mathbb EB<1$ 和独立休假 $S>0$，$\mathbb ES<\infty$。新规则是每次服务清空后只休一次。休完若有工单，持续服务到清空；若没工单，则空着等待首件到达，再持续服务到清空。从一次开始休假到下一次开始休假仍是再生周期。

记 $\beta(s)=\mathbb Ee^{-sB}$、$\nu(s)=\mathbb Ee^{-sS}$、$\kappa(s)=s-\lambda(1-\beta(s))$。这一次休假完全无到达的概率是
$$
a=\mathbb Ee^{-\lambda S}=\nu(\lambda).
$$
该事件发生后，由独立增量，剩余空等时间服从独立速率 $\lambda$ 的指数分布。首件到达的工时也独立，产生一段从 $B$ 开始的正工作量。若休假期间已有至少一件到达，因工时严格为正，从 $S$ 开始的那段正工作量会包含随后的服务忙期，回到零才进入下一周期，不另留下空等尾段。

因此平均周期长度为
$$
\mathbb E\tau_{\mathrm{one}}
=\frac{\mathbb ES}{1-\rho}
+a\left(\frac1\lambda+\frac{\mathbb EB}{1-\rho}\right)
=\frac{\mathbb ES+a/\lambda}{1-\rho}.
\tag{35.1}
$$
第一段的均值不应在「确有到达」条件下重算：每个周期都有从 $S$ 开始的这段，其中没有到达的周期恰是在休假结束时达到零。

## 35.2　空闲项改变的是额外分布，不是普通排队项

**定理 35.1（单次休假的平稳等待分解）。** 用 $R$ 表示上一章的平稳休假余寿，定义 $J$ 为成功概率
$$
p=\frac{\mathbb ES}{\mathbb ES+a/\lambda}
$$
的 Bernoulli 变量。若 $W_0,R,J$ 独立，单次休假的平稳等待满足 $W_{\mathrm{one}}\overset d=W_0+JR$。因此
$$
\mathbb P(W_{\mathrm{one}}=0)=(1-\rho)(1-p),\qquad
\mathbb EW_{\mathrm{one}}-\mathbb EW_0=\frac{\mathbb ES^2}{2(\mathbb ES+a/\lambda)}
$$
在 $\mathbb EW_0$ 有限时成立后一个差值公式，允许额外期望为无穷；一般情形可把它写成 $\mathbb EW_{\mathrm{one}}=\mathbb EW_0+\mathbb E(JR)$，避免 $\infty-\infty$。

**证明。** 从 $S$ 起步的正值段占用变换分子由 (34.2) 给 $(1-\nu(s))/\kappa(s)$。概率为 $a$ 的额外路径包含空等（工作量为零）和从新工时 $B$ 起步的正值段，所以每周期总占用积分的期望为
$$
\frac{1-\nu(s)}{\kappa(s)}+a\left(\frac1\lambda+\frac{1-\beta(s)}{\kappa(s)}\right)
=\frac{1-\nu(s)+as/\lambda}{\kappa(s)}.
$$
除以 (35.1)，用 PASTA 得平稳等待变换
$$
\frac{(1-\rho)s}{\kappa(s)}
\left[
\frac{a/\lambda}{\mathbb ES+a/\lambda}
+\frac{\mathbb ES}{\mathbb ES+a/\lambda}\,
  \frac{1-\nu(s)}{s\mathbb ES}
\right].
$$
首因子是 $W_0$ 的变换，括号是 $JR$ 的变换，其中额外延迟以概率 $1-p$ 为零。普通无休假稳定系统的空闲比例为 $1-\rho$（也可让首因子中的 $s\to\infty$ 读出零点质量），$R$ 没有零点原子。两项非负且独立，故零点质量相乘。均值公式来自 $\mathbb E(JR)=p\mathbb ER$。

在同一组独立的 $W_0,R,J$ 上比较 $W_0+JR$ 与 $W_0+R$，得到单次休假等待被反复休假的等待随机支配；这是一条分布耦合，并非声称两台服务台用同一批真实到达时，在每一时刻的等待都按相同方式排序。

## 35.3　轻负载下，规则差异不会被平均掩盖

固定 $B,S$ 的分布，令 $\lambda\downarrow0$，则 $a=\mathbb E e^{-\lambda S}\to1$，$p\to0$。若 $\mathbb EB^2<\infty$，普通等待均值趋零；单次休假的额外分量由 $p\to0$ 而依概率趋零，反复休假的分量却仍是同一个 $R$。即使 $\mathbb ES^2=\infty$，这个弱意义对照仍成立，但任意正到达率时，单次休假的额外平均值也可以是无穷。区别不在工单少时休假变短，而在单次休假服务台大部分时刻真的空着。

## 习题

<div data-mb-exercise="ch35-ex01">

取 $\lambda=1/2$、$B=1$、$S=2$。求单次、反复两种休假下的平稳平均等待。

</div>

<div data-mb-exercise="ch35-ex02">

$S$ 是速率 $\theta>0$ 的指数变量。求单次休假分解中的 $a,p$，写出额外延迟的均值。

</div>

<div data-mb-exercise="ch35-ex03">

若 $\mathbb EB^2,\mathbb ES^2$ 有限，$\lambda\downarrow0$ 时两种休假政策的平均等待各趋多少？若只保留 $\mathbb ES<\infty$，哪些弱收敛结论仍成立？

</div>

<div data-mb-exercise="ch35-ex04">

另用再生周期的空闲占用时间，不用变换，求单次休假的等待零点质量。反复休假为什么没有这一项？

</div>

<div data-mb-exercise="ch35-ex05">

固定 $\lambda=1$、$B=1/2$，比较均值都为一的确定性休假和指数休假。在单次规则中，哪一种的额外延迟更常为零，哪一种的额外平均等待较大？

</div>

## 延伸阅读

[Takagi 关于穷尽服务休假队列的时变分析](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/timedependent-process-of-mg1-vacation-models-with-exhaustive-service/18C3CECF312C72ABD655CC308FD91B21) 同时讨论反复休假与单次休假。本章仅用稳态再生占用推导虚拟等待，无须先求解完整时变过程。
