# 第一百零二章　弱极限下 Lelong 数的上半连续性

在光滑势中，每一点的 Lelong 数都为零；但一列光滑势却可能收敛到带有非零 Lelong 数的对数奇点。因此，即使知道流或势的弱极限，仍不能简单地交换极限与越来越小的球。上一章的质量单调性给出一种恰当的控制：先固定一个比观测尺度更大的球，以它的质量作统一上界，然后才让这个球缩小。通过这一步可以证明 Lelong 数对弱收敛与观测点移动的联合上半连续性。

## 102.1　迹测度的局部弱收敛

设 $T_j,T$ 是域 $D\subset\mathbb C^n$ 上的闭正 $(1,1)$ 流，且 $T_j\to T$ 于流的弱意义，即对每个光滑紧支撑 $(n-1,n-1)$ 测试形式配对均收敛。固定标准形式 $\beta=\mathcal D\|z\|^2$，记
$$
               \mu_j=T_j\wedge\beta^{n-1},
                      \qquad \mu=T\wedge\beta^{n-1}.
$$
由定义，对每个光滑紧支撑标量函数 $\chi$，有 $\int\chi\,d\mu_j\to\int\chi\,d\mu$。对任意紧集 $K\Subset D$，取不小于 $1$ 于 $K$ 的非负光滑紧支撑截断，配对收敛给出 $\sup_j\mu_j(K)<\infty$。故对任意连续紧支撑标量函数，可以在其支撑的稍大固定紧邻域内进行光滑一致逼近，借助上述质量控制将收敛结论推广。这证明迹测度也局部弱收敛。

特别地，对于紧集 $K\Subset D$，
$$
                         \limsup_j \mu_j(K)\le\mu(K).
\tag{102.1}
$$
这是因为在 $K$ 的任意相对紧开邻域 $W$ 内，取介于 $0$ 和 $1$ 的紧支撑连续函数，等于 $1$ 于 $K$，则上极限不超过其对 $\mu$ 的积分，后者不超过 $\mu(W)$。最后由 Radon 测度的外正则性对 $W$ 取下确界。

## 102.2　固定半径与移动中心的联合控制

**定理 102.1。** 设 $T_j,T$ 如上，$a_j\in D$、$a_j\to a\in D$。则
$$
                         \limsup_{j\to\infty}\nu(T_j,a_j)
                                          \le \nu(T,a).
\tag{102.2}
$$

**证明。** 先固定 $R>0$，使 $\overline B(a,R)\Subset D$，且 $\mu(\partial B(a,R))=0$。这类半径总可选任意小，因为各球面彼此不交、在一个紧球内测度有限，带正球面质量的半径至多可数。取任意 $0<r<R$。当 $j$ 充分大时，$B(a_j,r)$ 包含于 $\overline B(a,R)$。由第一百章归一化质量的单调性，
$$
 \nu(T_j,a_j)\le\frac{\mu_j(B(a_j,r))}{r^{2n-2}}
                 \le\frac{\mu_j(\overline B(a,R))}{r^{2n-2}}.
$$
这里以 $a_j$ 为中心使用标准平移坐标，$\beta$ 在平移下不变。用 (102.1) 得
$$
                 \limsup_j\nu(T_j,a_j)
                       \le\frac{\mu(\overline B(a,R))}{r^{2n-2}}
                        =\frac{\mu(B(a,R))}{r^{2n-2}}.
$$
令 $r\uparrow R$，得到 $\limsup_j\nu(T_j,a_j)\le M_{T,a}(R)/R^{2n-2}$。最后令无正球面质量的 $R\downarrow0$，由 (100.6) 即得 (102.2)。证毕。

特别地令 $T_j=T$，得 $a\mapsto\nu(T,a)$ 上半连续。若 $c>0$，其上水平集
$$
                    E_c(T)=\{a\in D:\nu(T,a)\ge c\}
$$
在 $D$ 中相对闭。这里只证明了闭性；更深的 Siu 解析性定理指出正闭流的这类正 Lelong 水平集为解析集，但闭性本身并不蕴含这个结论，也不足以作为该定理的证明。

从质量估计还可得到任意紧集上的统一有界性：若 $K\Subset D$，取 $r>0$ 使所有 $\overline B(a,r)$（$a\in K$）落在同一个紧集 $L\Subset D$。则
$$
                   \sup_{a\in K}\nu(T,a)
                              \le r^{2-2n}\mu(L)<\infty.
\tag{102.3}
$$
对弱收敛的整列 $T_j$，右侧可用 $\sup_j\mu_j(L)$ 给出统一的有限上界。

## 102.3　平滑化可能使先取的 Lelong 数失去奇性

若 $u_j,u$ 都是局部可积 psh 且 $u_j\to u$ 于局部 $L^1$，由 (98.1) 有 $\mathcal D u_j\to\mathcal D u$ 于流的弱意义。令 $T_j=\mathcal D u_j$、$T=\mathcal D u$，定理 102.1 直接给
$$
                        \limsup_j\nu(u_j,a_j)\le\nu(u,a)
\tag{102.4}
$$
当 $a_j\to a$。这个结论为单向不等式，而非连续性。

例如 $u_j=\log(\|z\|^2+1/j)$ 光滑 psh，所以 $\nu(u_j,0)=0$。它在局部 $L^1$ 收敛到 $u=\log\|z\|^2$，而由第九十八章 $\nu(u,0)=1$，于是 (102.4) 取严格不等号。可直接观察到，对固定 $j$，光滑密度始终有限，归一化质量
$$
                \frac{\mu_{u_j}(B(0,r))}{r^{2n-2}}
                          =\frac{r^2}{r^2+1/j}
$$
当 $r\downarrow0$ 趋于零；而对固定 $r>0$ 先让 $j\to\infty$，右侧趋于 $1$，再令 $r\downarrow0$ 仍为 $1$。这是同一例子中两个极限次序产生不同结果的精确机制。

## 习题

<div data-mb-exercise="ch102-ex01">

**练习 102.1。** 证明一份局部有限非负测度在固定紧球内只有至多可数个正质量球面。具体给出对每个质量阈值 $1/m$ 的球面数量上界。

</div>

<div data-mb-exercise="ch102-ex02">

**练习 102.2。** 若闭正流 $T_j$ 弱收敛到零流，利用 (102.3) 的固定球证明在任何紧集 $K\Subset D$ 上，$\sup_{a\in K}\nu(T_j,a)\to0$。

</div>

<div data-mb-exercise="ch102-ex03">

**练习 102.3。** 对 $u(z)=\log|z_1|^2$，求它在任意点 $a$ 的 Lelong 数。由此写出 $E_c(\mathcal D u)$ 对于 $c>0$ 的全部情况。

</div>

<div data-mb-exercise="ch102-ex04">

**练习 102.4。** 对 $u_j=\log(\|z\|^2+1/j)$，将 $r=j^{-\gamma}$（$\gamma>0$）代入归一化质量，求 $j\to\infty$ 的极限。比较不同 $\gamma$ 的情形。

</div>

<div data-mb-exercise="ch102-ex05">

**练习 102.5。** 设闭正流 $T_j\to T$ 且 $a_j\to a$，所有 $a_j$ 都满足 $\nu(T_j,a_j)\ge c>0$。证明 $a\in E_c(T)$。说明为什么该性质也可直接用来证明固定 $T$ 的上水平集相对闭。

</div>

[本章习题解答](SOLUTIONS.md#第一百零二章)
