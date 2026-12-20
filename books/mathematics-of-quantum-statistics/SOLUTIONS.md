# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1**

由定义 1.1，$S$ 固定 $E_{11}$，互换 $E_{12}$ 与 $E_{21}$，不对系数取共轭。因此
$$
S\psi=\frac{E_{11}+2E_{21}+\mathrm i E_{12}}{\sqrt6}.
$$
按命题 1.4 取半和、半差，再用命题 1.5 的 $s_{12},a_{12}$ 表示，得
$$
P_+\psi=\frac1{\sqrt6}\left(E_{11}+
\frac{2+\mathrm i}{\sqrt2}s_{12}\right),\qquad
P_-\psi=\frac{2-\mathrm i}{\sqrt{12}}a_{12}.
$$
命题 1.5 保证 $E_{11}$ 与 $s_{12}$ 是相互正交的单位向量，$a_{12}$ 也是单位向量。又因 $|2+\mathrm i|^2=|2-\mathrm i|^2=5$，所以
$$
\|P_+\psi\|^2=\frac{1+5/2}{6}=\frac7{12},\qquad
\|P_-\psi\|^2=\frac5{12}.
$$
若交换保持射线，则 $S\psi=\lambda\psi$，且命题 1.2 的 $S^2=I$ 迫使 $\lambda=\pm1$。按投影公式，此时必有一个投影为零。这里两个投影都非零，所以交换不保持 $\mathbb C\psi$。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2**

记 $\alpha=\langle u,v\rangle_H$。由第 1.1 节的张量积内积公式，两个乘积向量 $u\otimes v$ 与 $v\otimes u$ 都是单位向量，并且
$$
\langle u\otimes v,v\otimes u\rangle_{\mathcal K}
=\langle u,v\rangle_H\langle v,u\rangle_H=|\alpha|^2.
$$
定义 1.1 和命题 1.4 给出 $P_\pm(u\otimes v)=(u\otimes v\pm v\otimes u)/2$。展开范数平方，得到
$$
\|P_\pm(u\otimes v)\|^2
=\frac14(1+1\pm 2|\alpha|^2)
=\frac{1\pm|\alpha|^2}{2}.
$$
由内积的线性约定，$v-\alpha u$ 与 $u$ 正交。因此 $\|v-\alpha u\|^2=1-|\alpha|^2$。反对称投影为零等价于 $|\alpha|^2=1$，也就等价于 $v=\alpha u$。由于 $u,v$ 都非零，这正是它们线性相关的条件。若 $|\alpha|^2<1$，将反对称投影除以其范数，得到
$$
\frac{u\otimes v-v\otimes u}{\sqrt{2(1-|\alpha|^2)}}.
$$

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3**

按例题 1.9 的下标，令 $s_{01}=(E_{01}+E_{10})/\sqrt2$、$a_{01}=(E_{01}-E_{10})/\sqrt2$。由命题 1.5，$s_{01}\in\mathcal K_+$，$a_{01}\in\mathcal K_-$。算子 $A$ 只作用于第一因子，所以 $AE_{01}=0$、$AE_{10}=\varepsilon E_{10}$。于是
$$
As_{01}=\frac{\varepsilon}{\sqrt2}E_{10}
=\frac{\varepsilon}{2}(s_{01}-a_{01}).
$$
因为 $\varepsilon>0$，这个向量有非零的反对称分量。由命题 1.4 的直和分解，它不在 $\mathcal K_+$ 中。

对任意 $u,v\in H$，先交换、再作用 $A$、最后交换，得到
$$
SAS(u\otimes v)=S(hv\otimes u)=u\otimes hv.
$$
乘积向量张成 $\mathcal K$，故 $SAS=I_H\otimes h$。于是 $B=(h\otimes I_H+I_H\otimes h)/2$。按命题 1.7，这个算子与 $S$ 对易；因此对 $S\psi=\sigma\psi$ 的向量，有 $SB\psi=BS\psi=\sigma B\psi$，所以 $B$ 保持 $\mathcal K_+$ 和 $\mathcal K_-$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4**

以 $0,1,2$ 为下标，使用命题 1.5 的 $E_{ii},s_{ij},a_{ij}$。按命题 1.7，每个这样的向量的能量都是两个下标对应的单粒子能量之和。两个下标都是 $0$ 时，总能量为 $0$；恰有一个下标为 $0$ 时，总能量为 $\varepsilon$；两个下标都非零时，总能量为 $2\varepsilon$。逐组列出得到：

| 能量 | 对称子空间中的基向量 | 重数 | 反对称子空间中的基向量 | 重数 |
| --- | --- | --- | --- | --- |
| $0$ | $E_{00}$ | $1$ | 无 | $0$ |
| $\varepsilon$ | $s_{01},s_{02}$ | $2$ | $a_{01},a_{02}$ | $2$ |
| $2\varepsilon$ | $E_{11},E_{22},s_{12}$ | $3$ | $a_{12}$ | $1$ |

命题 1.5 保证表中没有漏项。由定义 1.8，
$$
Z_+(\beta)=1+2e^{-\beta\varepsilon}+3e^{-2\beta\varepsilon},
\qquad
Z_-(\beta)=2e^{-\beta\varepsilon}+e^{-2\beta\varepsilon}.
$$
所求的反对称态可取
$$
a_{12}=\frac{e_1\otimes e_2-e_2\otimes e_1}{\sqrt2}.
$$
其中每一项的两个因子都属于能量为 $\varepsilon$ 的单粒子本征空间，但 $e_1$ 与 $e_2$ 是不同的正交方向，所以反对称组合非零。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5**

取 $h$ 的一组标准正交本征基。由命题 1.5 和命题 1.7，每个对角项 $E_{ii}$ 只在对称子空间贡献一项 $e^{-2\beta\epsilon_i}$；每个 $i<j$ 则给两个子空间各贡献一项 $e^{-\beta(\epsilon_i+\epsilon_j)}$。定义 1.8 因而给出
$$
\begin{aligned}
Z_+(\beta)&=\sum_{i=1}^d e^{-2\beta\epsilon_i}
+\sum_{i<j} e^{-\beta(\epsilon_i+\epsilon_j)},\\
Z_-(\beta)&=\sum_{i<j}e^{-\beta(\epsilon_i+\epsilon_j)}.
\end{aligned}
$$
展开 $z(\beta)^2$，对角项之和是 $z(2\beta)$；每个 $i<j$ 的项则在有序下标 $(i,j)$ 和 $(j,i)$ 各出现一次。因此
$$
z(\beta)^2=z(2\beta)+2\sum_{i<j}e^{-\beta(\epsilon_i+\epsilon_j)}.
$$
将非对角项之和代回两个配分和，得到所求的 $(z(\beta)^2\pm z(2\beta))/2$。

在 $\beta=0$ 时，$z(0)=d$，所以 $Z_+(0)=d(d+1)/2$、$Z_-(0)=d(d-1)/2$，与命题 1.5 一致。若 $d=0$，所有和都是空和，两个配分和都为零。若 $d=1$，则 $Z_+(\beta)=e^{-2\beta\epsilon_1}$、$Z_-(\beta)=0$：对称空间只有一个能量方向，反对称空间没有可以计数的态。

</div>
