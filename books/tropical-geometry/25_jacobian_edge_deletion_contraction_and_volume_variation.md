# 第二十五章　从单边删缩读出 Jacobian 体积变化

上一章的树和能直接告诉我们，一条边的长度在体积平方里至多出现一次。但只读出一条直线关系还不够：这条边缩到零时留下的是什么环面？把它拉长以后，从总增长里扣掉这一条长边，还剩下哪一个图的体积？下面把树的删缩、环流格的基以及电阻网络里的替代路径放到一起，并用这些公式解释 Abel–Jacobi 映射沿每条边的局部度量。

## 25.1 删边和缩边分别对应斜率与截距

沿用[第二十四章](24_metric_jacobian_covolume_and_complement_tree_polynomial.md)的 $\Gamma,Z_\Gamma,C,M_\ell$。设 $e$ 既不是桥也不是自环。删去 $e$ 的图 $\Gamma\setminus e$ 仍连通；缩去 $e$ 的图 $\Gamma/e$ 是把它的两端认作一点，并保留所有其他边的原长度，允许缩完后产生新自环。记 $t=\ell_e$，只让 $t$ 变化。

**命题 25.1（单边删缩公式）。** 有
$$
 Z_\Gamma(t)=Z_{\Gamma/e}+t\,Z_{\Gamma\setminus e}.
\tag{25.1}
$$
当 $t\downarrow0$，环流格与缩边图的环流格有自然对应，内积极限就是缩边图的内积。特别地，Jacobian 的体积趋到 $\sqrt{Z_{\Gamma/e}}$，而 $t\uparrow\infty$ 时体积除以 $\sqrt t$，趋到 $\sqrt{Z_{\Gamma\setminus e}}$。

**证明。** 在生成树补集和中，把包含边 $e$ 的树和不包含边 $e$ 的树分开。前者在缩掉 $e$ 后与 $\Gamma/e$ 的生成树一一对应，非树边长度积不变。后者恰是 $\Gamma\setminus e$ 的生成树，补集积比删边后的项多一个 $t$。由此得到（25.1）。

为说明缩到零时格没有被偷偷换掉，将 $\Gamma$ 上环流的 $e$ 坐标去掉，在缩边图上必仍满足平衡。如果反过来给定缩边图的环流，未粘合时两个端点的边界失衡总和是零，且其余各点已经平衡。给 $e$ 填入唯一一个流量就能补足两端的失衡；当其余坐标都是整数时，这个流量也是整数。因此有格同构。在该同构下，原能量是缩边能量加 $t$ 乘所补流量的平方，所以 $t\downarrow0$ 恰得到缩边图的内积。这同时说明非自环缩边不降低亏格。两条体积极限再对（25.1）取平方根即得。

若 $e$ 是桥，所有环流的该坐标为零，体积与 $t$ 无关；缩桥仍给同一度量环流格。若 $e$ 是自环，它是与其余边正交的一条独立整数方向，$Z_\Gamma=t Z_{\Gamma\setminus e}$。此时把自环缩成一个点会降低亏格，不能把非自环的第一条体积极限照搬过来。

## 25.2 截距除以斜率是一份替代路径电阻

**命题 25.2（删边图上的有效电阻）。** 对既非桥也非自环的 $e$，令 $\rho_e$ 为 $\Gamma\setminus e$ 中 $e$ 两端的有效电阻，电阻取为各边长度。则
$$
\frac{Z_{\Gamma/e}}{Z_{\Gamma\setminus e}}=\rho_e,\qquad
Z_\Gamma(t)=Z_{\Gamma\setminus e}(t+\rho_e).
\tag{25.2}
$$

**证明。** 在删边后的连通图上，取整数路径链 $b$ 从 $e$ 的终点回到起点，所以 $e+b$ 是环流。取一个删边环流格基，再加 $e+b$，得到原图环流格基：任意环流的 $e$ 系数若为整数 $k$，减 $k(e+b)$ 就成为删边图上的整数环流，且分解唯一。在这组基下 Gram 阵写为
$$
\begin{pmatrix}
M_{\rm del}&c\\
c^{\mathsf T}&t+\|b\|_\ell^2
\end{pmatrix},
$$
其中 $M_{\rm del}$ 为删边 Gram 阵，$c$ 是 $b$ 与其基向量的内积列。消去首块，得到行列式为 $\det M_{\rm del}$ 乘
$$
t+\|b\|_\ell^2-c^{\mathsf T}M_{\rm del}^{-1}c .
$$
若删边后无环，约定该交叉项为零即可。剩下的两项之差是 $b$ 在删边图环流空间的正交补分量的能量，因为投影系数满足 $M_{\rm del}x=c$。而所有与 $b$ 同边界的实流组成 $b$ 加上删边图环流空间；由[第十七章的电阻最小能量公式](17_jacobian_distance_effective_resistance_and_bridges.md)，该正交补的能量恰为 $\rho_e$。由此得第二式，与（25.1）的截距比较即得第一式。

这条公式不假定删边后一定只有唯一替代路径。存在多条路径时，$\rho_e$ 是可分流的最小能量，并不等于最短替代路径长。式（25.2）分解的是行列式；仅从这个 Schur 等式还不能断言在整个整数环面上也有无扭曲的度量直积。

## 25.3 体积导数恰好读出边在环面里的速度

把 $C$ 的第 $e$ 行的转置记为 $c_e$，则 $M_\ell=\sum_e\ell_e c_e c_e^{\mathsf T}$。固定参考点 $o$，记沿边 $e$ 以单位弧长移动时 $\operatorname{AJ}(p-o)$ 的局部速度模长为 $v_e$，如第十七章所定义。

**定理 25.3（对数体积的导数与局部速度）。** 对所有边，
$$
\frac{\partial\log Z_\Gamma}{\partial\ell_e}
=c_e^{\mathsf T}M_\ell^{-1}c_e=v_e^2.
\tag{25.3}
$$
并且
$$
\frac{\partial^2\log Z_\Gamma}
 {\partial\ell_f\,\partial\ell_e}
=-(c_e^{\mathsf T}M_\ell^{-1}c_f)^2 .
\tag{25.4}
$$
因此 $\partial_{\ell_e}\log\operatorname{vol}(J)=v_e^2/2$。对非桥非自环，有 $v_e^2=1/(\ell_e+\rho_e)$，其中 $\rho_e$ 按命题 25.2 取。对桥速度为零，自环速度平方为 $1/\ell_e$。

**证明。** 对任一可逆 $M$，秩一改变有 $\det(M+h\,c c^{\mathsf T})=\det(M)(1+h\,c^{\mathsf T}M^{-1}c)$；提取 $M$ 后只需用线性行列式展开，含两个改动列的项因共线而为零，剩余的一阶和为迹。这就给（25.3）的第一步。

在长度内积下，单位边向量 $e$ 的环流投影可写 $Cz$。垂直条件 $C^{\mathsf T}R_\ell(e-Cz)=0$ 给 $M_\ell z=\ell_e c_e$；单位弧长移动的环流速度即 $Cz/\ell_e=C M_\ell^{-1}c_e$，其长度平方为 $c_e^{\mathsf T}M_\ell^{-1}c_e$，给第二步。再对 $M_\ell M_\ell^{-1}=I$ 求 $\ell_f$ 导数，得到 $\partial_{\ell_f}M_\ell^{-1}=-M_\ell^{-1}c_f c_f^{\mathsf T}M_\ell^{-1}$，代回便得（25.4）。体积是 $Z_\Gamma^{1/2}$，所以其对数导数多一个二分之一；三种边的显式结果由（25.2）和上面的桥、自环公式直接得到。若无环流，$Z_\Gamma=1$ 且速度为零，可单独读作所有导数为零。

因此拉长一条边会使其余边的这些速度平方不增。局部速度与全局体积的这份联系，也可与 [Baker 与 Faber 对热带 Abel–Jacobi 映射的度量研究](https://arxiv.org/abs/0905.1679)并读。

## 习题

<div data-mb-exercise="ch25-ex01">

三个平行边的长度为 $t,b,c$。删去或缩去长为 $t$ 的边，各得到什么图？分别算 $Z_{\Gamma\setminus e}$、$Z_{\Gamma/e}$、$\rho_e$，并写出 $t\uparrow\infty$ 时归一化体积的极限。

</div>

<div data-mb-exercise="ch25-ex02">

两个顶点间有一条桥长 $t$，两个顶点各挂一个自环，长 $a,b$。写出三个速度平方；解释缩去桥与缩掉其中一个自环时长度内积和亏格各怎样变化。

</div>

<div data-mb-exercise="ch25-ex03">

不用在边空间对投影求迹，改用（24.2）的齐次性与（25.3），证明 $\sum_e\ell_e v_e^2=g$，并用第十七章的速度式重新导出 Foster 求和式。

</div>

<div data-mb-exercise="ch25-ex04">

对长 $a,b,c$ 的三平行边，直接从 $Z=ab+ac+bc$ 算 $\partial_a\partial_b\log\operatorname{vol}(J)$。该导数是否可能为正？若 $a,b,c>0$，何时可能恰为零？

</div>

<div data-mb-exercise="ch25-ex05">

一个四边形上加入连接一对对顶点的对角线，长 $t$。沿原四边形从这两个端点互相绕行的两条路径，总长为 $u=a+b$、$v=c+d$。求 $Z_\Gamma$、对角线的 $\rho_e$ 和局部速度平方，并检查 $t\downarrow0$ 对应的图。

</div>
