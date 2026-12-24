# 第九十八章　紧 ANR 的有限多面体同伦支配

紧度量 ANR 具有邻近映射同伦稳定性，因此可以尝试用有限神经复形来描述它的同伦信息。对一般紧度量空间，有限开覆盖神经只能近似描述局部重叠关系，未必能够构造从神经实现回到原空间的连续映射。本章利用邻域退缩，把神经的重心组合先放入 Hilbert 立方体，再退缩到原空间，建立从紧 ANR 到有限多面体、再回到自身的同伦支配。作为直接的代数后果，紧 ANR 的整数 Čech 上同调每个次数有限生成，且足够高次数均为零。

## 98.1　同伦支配的定义

称空间 $K$ 被空间 $P$ 同伦支配，如果存在连续映射
$$
f:K\to P,\qquad g:P\to K,\qquad g\circ f\simeq\operatorname{id}_K.
\tag{98.1}
$$
这里并不要求 $f\circ g\simeq\operatorname{id}_P$。因此同伦支配通常比同伦等价弱，不能仅凭 (98.1) 就把两个空间的同伦型完全认同。

当 $K$ 是紧度量 ANR 时，可嵌入 Hilbert 立方体 $H$，并有开邻域 $W\supseteq K$ 和退缩 $r:W\to K$。沿用第九十六章的一致度量 $d_H$ 和凸组合估计。

## 98.2　神经上的重心映射及退缩

**定理 98.1（紧 ANR 被有限多面体同伦支配）。** 若 $K$ 是非空紧度量 ANR，则存在有限单纯复形 $N$，以及连续映射 $f:K\to|N|$、$g:|N|\to K$，满足 (98.1)。若 $\dim K\leq d<\infty$，还可以令 $\dim N\leq d$（单纯复形的组合维数）。

**证明。** 在 $H$ 中取正数 $\rho$，使闭 $\rho$ 邻域
$$
K_\rho=\{z\in H:d_H(z,K)\leq\rho\}
$$
包含于 $W$。这是可能的，因为 $K$ 紧且 $W$ 开，若补集非空则到补集的距离为正；若补集为空任取小正数。$K_\rho$ 为紧集，$r$ 在其上一致连续。由第九十六章定理 96.2，取正数 $\delta$ 使 $K$ 中一致距离小于 $\delta$ 的映射同伦。再取 $0<\eta<\rho$ 足够小，使对任意 $u,v\in K_\rho$，
$$
d_H(u,v)<\eta\quad\Longrightarrow\quad
d_H(r(u),r(v))<\delta/2.
\tag{98.2}
$$

取 $K$ 的有限非空相对开覆盖 $\mathcal U=(U_i)$，每个成员直径严格小于 $\eta$。若另有覆盖维数上界 $d$，再取重数至多 $d+1$ 的有限开细化，仍满足直径条件，把该细化作为新的 $\mathcal U$。令 $N=N(\mathcal U)$ 为其神经，若重数至多 $d+1$，任意单纯形最多含 $d+1$ 个顶点，故组合维数至多 $d$。

为每个 $U_i$ 选点 $a_i\in U_i$。用与覆盖相从属的距离权重 $\phi_i$ 指定连续神经映射
$$
f(x)=(\phi_i(x))_i\in|N|,\qquad
\phi_i(x)>0\Longrightarrow x\in U_i,\quad\sum_i\phi_i(x)=1.
$$
定义环境中的重心映射
$$
\widetilde g:|N|\longrightarrow H,\qquad
\widetilde g((t_i))=\sum_i t_i a_i.
\tag{98.3}
$$
它连续（每个坐标连续），且凸组合确实在 $H$ 中。对于任意神经点 $(t_i)$，正系数下标对应一个单纯形，故存在 $x$ 属于这些 $U_i$ 的共同交。于是每个对应的 $a_i$ 到 $x$ 的距离均小于 $\eta$，凸组合估计得
$$
d_H(\widetilde g((t_i)),x)\leq
\sum_i t_i d_H(a_i,x)<\eta<\rho.
$$
于是整个 $\widetilde g$ 的像包含于 $K_\rho\subseteq W$，可定义 $g=r\circ\widetilde g:|N|\to K$。

当将点代入 $f(x)$ 时，原点 $x$ 自身就是正权重覆盖成员的共同点，因而 $d_H(\widetilde g(f(x)),x)<\eta$。应用 (98.2) 与 $r(x)=x$ 得
$$
d_H(g(f(x)),x)<\delta/2.
$$
第九十六章的邻近映射同伦结论给 $g\circ f\simeq\operatorname{id}_K$。故得到所需的有限多面体同伦支配，证毕。

此构造的关键是对任意一个神经单纯形找到共同的覆盖点，确保它对应的凸组合处于邻域退缩定义域。单纯形组合本身可能离开原空间 $K$，但只需留在 $W$，便可以连续回到 $K$。

## 98.3　同伦支配对 Čech 群的代数后果

**推论 98.1（紧 ANR 的 Čech 群有限生成）。** 非空紧度量 ANR $K$ 的每个整数 Čech 上同调群 $\check H^r(K;\mathbb Z)$ 有限生成，并且在足够高次数为零。

**证明。** 取定理 98.1 的有限多面体支配 $f:K\to|N|$、$g:|N|\to K$。由同伦不变性，
$$
f^*\circ g^*=(g\circ f)^*=\operatorname{id}_{\check H^r(K)}.
$$
因此 $g^*$ 单射、$f^*$ 满射，且 $\check H^r(K)$ 认同为 $\check H^r(|N|)$ 的直和因子：任取 $b\in\check H^r(|N|)$，可唯一分解成
$$
b=g^*f^*(b)+(b-g^*f^*(b)),
$$
第二项属于 $\ker f^*$，第一项属于 $\operatorname{im}g^*$，二者交为零。

有限多面体的 Čech 上同调等于有限单纯复形上同调（定理 76.1）；后者由有限秩自由阿贝尔上链组成，所以各上同调群有限生成，且超过单纯维数时为零。直和因子也有限生成，因此所求群有同样的性质。证毕。

若 $K$ 已知覆盖维数至多 $d$，定理 98.1 还可选 $d$ 维神经，直接得到 $r>d$ 的 Čech 群为零，与第七十五章的通用维数上界一致。

## 98.4　一个与局部结构论证相互独立的反例判据

第九十六章从局部收缩性质说明 Hawaiian earring 不是 ANR。现在也能从其绝对 Čech 群计算得到相同结论：第七十三、七十四章的相关计算表明其一阶 Čech 群为可数个整数群的直和，因此不是有限生成群。这与推论 98.1 矛盾。

Cantor 悬挂也具有可数无穷秩的一阶 Čech 群（第八十章）。尽管它是道路连通紧空间，且第八十二章证明覆盖维数恰为一，它仍不能是 ANR。由此可见，有限覆盖维数和道路连通都不足以推出 ANR；这里的有限生成性提供了另一个有效、可验证的必要条件。

## 习题

[查看本章题解](SOLUTIONS.md#第九十八章)

<div data-mb-exercise="ch98-ex01" data-mb-answer="ch98-ex01-answer">

**练习 98.1（重心距离估计）。** 假设同一个神经单纯形的三顶点代表到共同点的距离分别不超过 $1/10,1/5,1/20$，重心权重为 $1/2,1/4,1/4$。给出凸组合到共同点的距离上界。

</div>

<div data-mb-exercise="ch98-ex02" data-mb-answer="ch98-ex02-answer">

**练习 98.2（同伦支配与单射）。** 若 $g\circ f\simeq\operatorname{id}_K$，证明 $g^*$ 单射、$f^*$ 满射，并明确写出 $\check H^r(P)$ 中的直和分解。

</div>

<div data-mb-exercise="ch98-ex03" data-mb-answer="ch98-ex03-answer">

**练习 98.3（有限阿贝尔群因子）。** 若某空间 $K$ 被有限多面体 $P$ 同伦支配，且 $\check H^r(P)\cong\mathbb Z^2\oplus\mathbb Z/3\mathbb Z$，解释为什么 $\check H^r(K)$ 的自由秩至多二，且其挠子群是 $\mathbb Z/3\mathbb Z$ 的子群。

</div>

<div data-mb-exercise="ch98-ex04" data-mb-answer="ch98-ex04-answer">

**练习 98.4（维数和神经组合维数）。** 若 $K$ 是覆盖维数至多二的紧 ANR，解释为何定理 98.1 可选没有三阶单纯形的神经，并利用同伦支配证明 $\check H^3(K)=0$。

</div>

<div data-mb-exercise="ch98-ex05" data-mb-answer="ch98-ex05-answer">

**练习 98.5（无穷秩的反例）。** 若非空紧空间 $K$ 的某个正次数 Čech 群为 $\bigoplus_{j\geq1}\mathbb Z$，利用有限多面体同伦支配证明它不可能是紧度量 ANR（假设其可度量）。

</div>
