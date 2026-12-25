# 第四十一章　稳定原子依次被抽走，为什么每次删除都改变参数

伽马点图被抽走一个原子后，重新归一可以从头再来。但若大原子的尾部从指数变为幂律，原来的删除性质不再原样成立。正确的闭合方式是把余图放进一族按总质量重加权的概率律中。每一次抽走点，重加权指数恰好增加一个固定量；这个量也决定样本中不同点的种类数从对数级变为幂级。

## 41.1　总量的负幂为新的概率律提供归一常数

固定 $0<\alpha<1$，泊松原子的大小强度为

$$
\nu_\alpha(dx)=c_\alpha x^{-1-\alpha}\,dx,\qquad
c_\alpha=\frac{\alpha}{\Gamma(1-\alpha)}.
$$

位置仍可加独立连续标记，这里只追踪大小。小点质量的积分有限，大点数的强度有限，总强度无限，故 $T=\sum_iJ_i$ 几乎处处正且有限。对强度积分分部可得 $\int_0^\infty(1-e^{-sx})\nu_\alpha(dx)=s^\alpha$，因此 $\mathbb E e^{-sT}=e^{-s^\alpha}$。这就是本章采用的正稳定总量约定。

记 $P$ 为该点图的概率律。给定参数 $\vartheta\ge0$，定义倾斜律

$$
\frac{dQ_\vartheta}{dP}=\frac{T^{-\vartheta}}{m_\vartheta},
\qquad m_\vartheta=\mathbb ET^{-\vartheta}.
$$

当 $\vartheta>0$，用 $t^{-\vartheta}=\Gamma(\vartheta)^{-1}\int_0^\infty s^{\vartheta-1}e^{-st}\,ds$，按非负被积函数交换积分，再令 $u=s^\alpha$，得到

$$
m_\vartheta=\frac{\Gamma(\vartheta/\alpha)}
                  {\alpha\Gamma(\vartheta)}
            =\frac{\Gamma(1+\vartheta/\alpha)}{\Gamma(1+\vartheta)}.
$$

最后一个式子在 $\vartheta=0$ 也给出 $m_0=1$。所以每个 $Q_\vartheta$ 都可真正归一。重权后点图一般不再是泊松点图，下一节先转回 $P$ 才用 Mecke 公式。

## 41.2　一次删点把倾斜参数从 $\vartheta$ 移到 $\vartheta+\alpha$

在 $Q_\vartheta$ 下给定原图按质量比例择一原子，记其占比为 $V$，删除后的未归一点图为 $N'$。用原泊松律 $P$ 的 Mecke 公式，对额外大小 $x$ 与余图总量 $S$ 积分；选择权重和倾斜权重共同给出

$$
\frac{c_\alpha}{m_\vartheta}x^{-1-\alpha}
        \frac{x}{x+S}(x+S)^{-\vartheta}\,dx.
$$

对固定的余图，令 $v=x/(x+S)$，用 $dx=S(1-v)^{-2}\,dv$。上式化为

$$
\frac{c_\alpha}{m_\vartheta}
\,v^{-\alpha}(1-v)^{\vartheta+\alpha-1}\,dv\cdot S^{-(\vartheta+\alpha)}.
$$

于是联合积分正好分成一项依赖 $v$ 和一项依赖余图。分别归一得到 $V\sim\operatorname{Beta}(1-\alpha,\vartheta+\alpha)$，$N'\sim Q_{\vartheta+\alpha}$，且两者独立。与[伽马点图](40_gamma_poisson_atoms_and_size_biased_deletion.md)不同，这里删后的整张未归一点图服从一个新倾斜律；证明没有假设归一化质量独立于总质量。

## 41.3　断棒仍用独立比例，但后几个比例越来越小

反复在余图上应用删除恒等式，得独立的

$$
V_j\sim\operatorname{Beta}(1-\alpha,\vartheta+j\alpha),\qquad
P_j=V_j\prod_{i<j}(1-V_i).
$$

仍需确认 $\sum_jP_j=1$。余量 $R_m=\prod_{j\le m}(1-V_j)$ 的期望是

$$
\mathbb ER_m
=\prod_{j=1}^m\left(1-\frac{1-\alpha}{\vartheta+1+(j-1)\alpha}\right).
$$

分数之和发散，故由 $\log(1-x)\le -x$ 知乘积趋零。余量非负单调，得 $R_m\downarrow0$ 几乎处处。对 $P_j$ 降序排列得到通常记为 $\operatorname{PD}(\alpha,\vartheta)$ 的质量分布。在原稳定点过程中取 $\vartheta=0$，不表示删过一次仍是未倾斜状态；第一个比例的第二个形状参数已经是 $\alpha$。

## 41.4　同一族删点公式给出块的增长规则

从归一后的原图独立重复抽取标签。设 $n_1,\ldots,n_k$ 是某个指定分割的块大小，$n=\sum_i n_i\ge1$。记上升阶乘 $(a)_r=a(a+1)\cdots(a+r-1)$，$(a)_0=1$。与上章一样，先让含首标签的给定块独占首抽原子，并让其余标签避开该原子。其需要的 beta 矩为

$$
\mathbb E[V^{n_1-1}(1-V)^{n-n_1}]
=\frac{(1-\alpha)_{n_1-1}(\vartheta+\alpha)_{n-n_1}}
       {(\vartheta+1)_{n-1}}.
$$

在余图里，对剩下的块递归，参数变为 $\vartheta+\alpha$。若 $k=1$，余图没有标签，直接用上式；若 $k>1$，余下分割的分母 $(\vartheta+\alpha+1)_{n-n_1-1}$ 与上式的第二个上升阶乘相消，剩一个 $\vartheta+\alpha$。据此按 $k$ 归纳，得到

$$
p_{\alpha,\vartheta}(n_1,\ldots,n_k)
=\frac{\displaystyle\prod_{j=1}^{k-1}(\vartheta+j\alpha)}
       {(\vartheta+1)_{n-1}}
 \prod_{i=1}^k(1-\alpha)_{n_i-1},
$$

其中空乘积是一。用加入一个标签前后之比，旧块 $i$ 得到的概率是 $(n_i-\alpha)/(\vartheta+n)$，另立新块的概率是 $(\vartheta+k\alpha)/(\vartheta+n)$。它们之和为一。新块的机会现在取决于已经见过多少块，而不只取决于抽了几次。这正是两类点图在抽样增长上的分岔。

## 习题

<div data-mb-exercise="ch41-ex01">

不用“这是联合概率故常数必对”的论证，直接把 $c_\alpha m_{\vartheta+\alpha}/m_\vartheta$ 化成 $\operatorname{Beta}(1-\alpha,\vartheta+\alpha)$ 密度的归一常数。

</div>

<div data-mb-exercise="ch41-ex02">

当 $\alpha=1/2,\ \vartheta=0$，求三次独立按图取样时恰有一块、两块、三块的概率，并用预测规则复核。

</div>

<div data-mb-exercise="ch41-ex03">

令 $\vartheta=0$。从新块概率推导 $\mathbb E K_n$ 的精确伽马函数公式，求它除以 $n^\alpha$ 的极限。

</div>

<div data-mb-exercise="ch41-ex04">

把稳定强度改成 $b\nu_\alpha$，其中 $b>0$。证明归一化质量在原泊松律与在相同参数 $\vartheta$ 的倾斜律下都不会因 $b$ 改变。

</div>

<div data-mb-exercise="ch41-ex05">

稳定模型取 $\vartheta=0$。选择伽马模型的 $\theta$ 使两者对于“两次抽到同一点”的边缘概率相同；然后比较两模型“三次都抽到同一点”的概率。

</div>
