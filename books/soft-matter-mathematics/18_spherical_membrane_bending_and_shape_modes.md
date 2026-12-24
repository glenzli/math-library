# 第十八章　球形膜上的鼓包，为什么低阶不一定耗弯曲能

在平膜上，一道皱纹的弯曲代价随波数很快增长。把膜闭合成一个球，再选一块凸起时，有两种低阶变化需要先识别：整体换半径与整体平移。它们都能改变从原点量出的“高度”，却不应被当成真正的形状皱折。这一章用曲率的无迹部分直接找出零方向，再用球谐函数分清哪一种鼓包最先需要弯曲代价。

## 18.1　把高斯曲率的拓扑项扣出来

考虑闭合、光滑、球面拓扑的材料薄膜。只取无自发曲率的 Helfrich 弯曲部分，在曲率约定 $H=(k_1+k_2)/2$ 下能量为
$$
E(\Sigma)=\frac{\kappa}{2}\int_\Sigma (2H)^2\,dA,\qquad \kappa>0 .
$$
这里 $k_1,k_2$ 是主曲率，采用球外法向时正球两主曲率都为 $1/R$。面积代价和体积约束推迟到下一章；曲率模型的来历可参阅 [Helfrich 的原始工作](https://doi.org/10.1515/znc-1973-11-1209)。

令 $S$ 为形状算子、$\mathring S=S-HI$ 为其无迹部分，$K=k_1 k_2$ 为高斯曲率。逐点有
$$
(2H)^2=4K+2|\mathring S|^2 .
$$
其中 $|\mathring S|^2=(k_1-k_2)^2/2$。Gauss–Bonnet 给 $\int_\Sigma K\,dA=4\pi$，故
$$
E(\Sigma)=8\pi\kappa+\kappa\int_\Sigma|\mathring S|^2\,dA . \tag{18.1}
$$
球上两曲率处处相等，后一项为零。因此球的这项能量与半径无关；若变形仍是球面拓扑，没必要在二阶时对两个可能很大的曲率项分别展开再消去。

## 18.2　无迹 Hessian 就够算第一笔代价

记单位球面为 $S^2$，以其标准度量 $g$ 和面积元 $d\omega$ 作参考。取固定光滑函数 $u:S^2\to\mathbb R$，用
$$
F_\varepsilon(n)=R(1+\varepsilon u(n))n\qquad(n\in S^2)
$$
表示半径为 $R$ 的球的小径向变形，$u$ 无量纲。以下的 $\nabla,\nabla^2,\Delta$ 默认作用在单位球面，且 $\Delta=\operatorname{div}\nabla$ 谱为非正。

**命题 18.1（无迹曲率的一阶项）。** 拉回到单位球面后，
$$
\mathring S_\varepsilon
=-\frac{\varepsilon}{R}\left(\nabla^2u-\tfrac12(\Delta u)g\right)^\sharp+O(\varepsilon^2),\qquad
dA_\varepsilon=R^2(1+2\varepsilon u+O(\varepsilon^2))d\omega . \tag{18.2}
$$
上标 $\sharp$ 表示用度量升起一个指标，把二次型读成切空间的线性算子。

**证明。** 对局部坐标，记 $e_i=\partial_i n$，则
$$
\partial_iF_\varepsilon=R[(1+\varepsilon u)e_i+\varepsilon u_i n],\qquad
g^\varepsilon_{ij}=R^2[(1+\varepsilon u)^2g_{ij}+\varepsilon^2u_i u_j].
$$
行列式开方给面积式。由这些切向量的正交关系，外法向为 $n_\varepsilon=n-\varepsilon\nabla u+O(\varepsilon^2)$。第二基本形式以 $b^\varepsilon_{ij}=\langle\partial_i n_\varepsilon,\partial_jF_\varepsilon\rangle$ 计，将 $\partial_i(\nabla u)$ 投到切平面给 $\nabla^2u$，因而
$$
b^\varepsilon_{ij}=R[g_{ij}+\varepsilon(u g_{ij}-(\nabla^2u)_{ij})]+O(\varepsilon^2).
$$
乘逆度量 $R^{-2}(g^{-1}-2\varepsilon u g^{-1})+O(\varepsilon^2)$ 得 $S_\varepsilon=R^{-1}[I-\varepsilon((\nabla^2u)^\sharp+uI)]+O(\varepsilon^2)$。取无迹部分时，$uI$ 是各向同性项，整项消去，就得到 (18.2)。

## 18.3　球谐谱中只有两个低阶零方向

**定理 18.2（球面弯曲的二次谱）。** 写 $u=\sum_{\ell,m}u_{\ell m}Y_{\ell m}$，其中采用以 $d\omega$ 归一的实球谐基，$\lambda_\ell=\ell(\ell+1)$、$\Delta Y_{\ell m}=-\lambda_\ell Y_{\ell m}$。则
$$
E(\Sigma_\varepsilon)=8\pi\kappa+\frac{\kappa\varepsilon^2}{2}
\sum_{\ell=0}^\infty\sum_{m=-\ell}^{\ell}
\lambda_\ell(\lambda_\ell-2)|u_{\ell m}|^2+O(\varepsilon^3). \tag{18.3}
$$
二次项恰在只含 $\ell=0,1$ 的位移上为零；真正的形变最低从 $\ell=2$ 开始。

**证明。** 在 (18.1) 中代入 (18.2)。弯曲平方项的一阶因子为零，留下 $\kappa\varepsilon^2\int|\nabla^2u-\tfrac12(\Delta u)g|^2\,d\omega$。在二维，平方展开并取迹给 $|\nabla^2u|^2-\tfrac12(\Delta u)^2$。积分 Bochner 恒等式：单位球的 Ricci 张量是 $g$，所以
$$
\tfrac12\Delta|\nabla u|^2=|\nabla^2u|^2+\langle\nabla u,\nabla\Delta u\rangle+|\nabla u|^2 .
$$
积分左边为零，分部积分得 $\int|\nabla^2u|^2=\int(\Delta u)^2-\int|\nabla u|^2$。因此二次项为 $\tfrac12\kappa\varepsilon^2\int[(\Delta u)^2-2|\nabla u|^2]\,d\omega$，由球谐正交和分部积分得到 (18.3)。光滑性使谱和收敛，并使几何展开对固定的 $u$ 在紧球面上一致。零阶为换半径，一阶球谐的法向分量是平移速度；后者是刚体平移的切向量，不是说只加线性径向项的路径在任意幅度都恰是平移。

这里的系数 $\lambda_\ell(\lambda_\ell-2)$ 在高阶按 $\ell^4$ 增长，与第十六章平膜的四次弯曲成本相呼应；但没有 $-2$ 的曲率修正，就会把平移误计为变形。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 对 $u=c$ 为常数，直接从新球的主曲率和面积计算弯曲能量。与面积的变化比较，说明这一零模式为何不会自动在有表面张力时仍无代价。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 取 $u(n)=a\cdot n$。不用球谐特征值直接证 $\nabla^2u=-u g$，并由 (18.1)–(18.2) 说明固定这条径向扰动时弯曲能量超额至多是哪一阶。它为何是刚体平移的一阶方向？

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 取轴对称 $u(n)=P_2(n_3)=(3n_3^2-1)/2$。直接算其平方积分，再求 (18.3) 中 $\varepsilon^2$ 的系数。这里的 $P_2$ 并未归一。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 取单位归一的 $Y_{2,0},Y_{3,0}$，令 $u=aY_{2,0}+bY_{3,0}$。求弯曲二次系数；若固定 $a^2+b^2=1$，哪一种组合的弯曲代价最低？

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 假设 $u$ 与全部 $\ell=0,1$ 模正交，证明 (18.3) 的二次系数至少为 $\kappa\|\Delta u\|_{L^2(S^2)}^2/3$，并验证常数锐利。

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
