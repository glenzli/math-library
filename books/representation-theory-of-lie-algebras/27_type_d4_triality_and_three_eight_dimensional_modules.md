# 第二十七章　D₄ 的三条臂为什么能交换三种八维表示

在八维正交空间里，自然模和两个半自旋模恰好都是八维，但三者的权完全不同，不能直接用一个线性同构把原有作用认成一样。真正发生的是正交李代数自身有一个三阶外自同构。改变被送入表示的李代数元素之后，这三种模才按环轮换。这一对称还能解释两个三十五维的中间外幂半块从哪里来，而不是只把它们当成碰巧等大的空间。

## 27.1　画在根系上的三条臂能抬成李代数自同构

取 $\mathfrak g=\mathfrak{so}_8(\mathbb C)$，沿用第二十四章的 $H_j,e_j$ 权坐标。在 $\bigwedge^2V\simeq\mathfrak g$ 上，两项自然模权相加给根 $\pm e_i\pm e_j$（$i\ne j$）；$u_j\wedge\xi_j$ 给零权 Cartan 方向。采用
$$
\alpha_1=e_1-e_2,\quad \alpha_2=e_2-e_3,\quad
\alpha_3=e_3-e_4,\quad \alpha_4=e_3+e_4
$$
为简单根。四条根的长度平方均为 $2$，将它们两两内积：第 $2$ 根与其余三根各内积为 $-1$，且其余三根互相正交，因此编号 $2$ 位于 Dynkin 图中央。置换 $\sigma=(1\,3\,4)$ 固定中央并循环三个端点。

**外部输入（Chevalley–Serre 表示）。** 采用复半单李代数的生成元关系定理：由简单根的 Cartan 矩阵 $a_{ij}$ 可用正负简单根生成元 $x_i,y_i$ 和简单余根 $h_i$ 生成 $\mathfrak g$；它们的定义关系由该矩阵和指标相等条件写成。特别地包括 $[h_i,h_j]=0$、$[x_i,y_j]=\delta_{ij}h_i$、$[h_i,x_j]=a_{ij}x_j$、$[h_i,y_j]=-a_{ij}y_j$，以及对异指标的 Serre 关系 $(\operatorname{ad}x_i)^{1-a_{ij}}x_j=0$ 与负端同式。此处不重证表示定理；见 [Pavel Etingof，Lie Groups and Lie Algebras I，第 24 讲](https://ocw.mit.edu/courses/18-745-lie-groups-and-lie-algebras-i-fall-2020/resources/mit18_745_f20_lec24_pdf/)。

因此把 $x_i,y_i,h_i$ 分别送到 $x_{\sigma(i)},y_{\sigma(i)},h_{\sigma(i)}$ 保持全部关系，给出自同态 $\theta$；逆置换给逆，故是自同构。因为它在三个简单生成元上有三循环，$\theta$ 的阶恰为 $3$。这里用小写 $h_i$ 表示简单余根，以区别第二十四章的对角坐标 $H_j$；例如 $h_1=H_1-H_2$、$h_4=H_3+H_4$。

## 27.2　表示要先扭转作用，才会进入下一份模

对任意 $\mathfrak g$ 模 $M$，定义其扭转 $\mathcal T_\theta M$：向量空间不变，令 $X$ 的新作用为原来的 $\theta^{-1}(X)$ 作用。若原最高权为 $\omega_i$，即 $\omega_i(h_j)=\delta_{ij}$，则原最高向量仍被所有新的 $x_j$ 消去，且 $h_j$ 现在在它上取值 $\omega_i(h_{\sigma^{-1}(j)})=\delta_{\sigma(i),j}$。故新最高权是 $\omega_{\sigma(i)}$，不是其逆循环。按余根配对直接解得
$$
\omega_1=e_1,\quad\omega_2=e_1+e_2,\quad
\omega_3=\tfrac12(e_1+e_2+e_3-e_4),\quad
\omega_4=\tfrac12(e_1+e_2+e_3+e_4).
$$

**定理 27.1（三种八维模的循环）。** 用上述 $\theta$ 扭转，三种不可约模按
$$
V\ \longmapsto\ S^-\ \longmapsto\ S^+\ \longmapsto\ V
\tag{27.1}
$$
循环，其中 $S^+$ 是偶次、$S^-$ 是奇次。自同构 $\theta$ 不是内自同构。

**证明。** 自然模的权是 $\pm e_i$，最高权是 $e_1$，且它不可约：这是第八章一次齐次谐多项式的对偶识别，也可由根算子连接所有自然模基线。第二十四章的半自旋计算给 $S^-$ 最高权 $\omega_3$（最高向量占用前三个位置），给 $S^+$ 最高权 $\omega_4$（占用全部四个位置）。判定同构只需最高权唯一性这一小部分：对固定最高权，PBW 给普适最高权模的顶权线一维，所有真子模的顶权分量为零；真子模之和因仍缺顶权线而为真，所以有唯一的简单商。扭转保持不可约且改变最高权如上，遂得 (27.1)。

若 $\theta$ 是内自同构，就由 $\exp(\operatorname{ad}Y)$ 这样的自同构复合而成。对任意有限维表示 $\rho$，沿这些因子扭转的作用都是用 $e^{\rho(Y)}$ 或其逆作矩阵共轭，故内自同构扭转不改变表示的同构类。但三种模最高权不同，(27.1) 并不保持自然模的类，矛盾。$\square$

也就是说，三者在不扭转时并不同构。这里直接建立的是复李代数层次的对称；到某个正交群的商、或到具体的实形式能否按同样约定下降，需要另问，不能仅凭这一定理推出。

## 27.3　三十五维从对称平方来到中间外幂

利用 $b$，将 $\operatorname{End}(V)$ 识别为 $V\otimes V$，再按转置和迹拆为
$$
\operatorname{End}(V)
=\mathbb C I_V\oplus \mathfrak g\oplus \operatorname{Sym}^2_0(V).
$$
这里 $\operatorname{Sym}^2_0$ 是去掉迹的对称张量，维数为 $8\cdot9/2-1=35$；它经 $b$ 对应二次谐多项式，由第八章不可约，最高权为 $2\omega_1$（由 $u_1\otimes u_1$ 给出，因为 $u_1$ 各向同性且被提升算子杀掉）。

在上一章分解的任一同号半自旋块中，零次项同样是标量，而二次项 $q_2$ 的图像是 $\mathfrak g$ 的自旋作用，因为
$$
q_2(v\wedge w)=\tfrac12[\gamma(v),\gamma(w)]=\rho(T_{v,w}).
$$
取商可精确识别剩余部分：任一模扭转时，$\rho\circ\theta^{-1}$ 的像作为算子子空间仍等于 $\rho(\mathfrak g)$，标量也不变；所以扭转预先去掉这两个子空间所得的商，与扭转后再去掉它们相同。上一章正给这些商为 $(\bigwedge^4 V)_-$ 和 $(\bigwedge^4 V)_+$。由定理 27.1，$\operatorname{Sym}^2_0(V)$ 因而扭转成这两个中间半块，它们不可约且最高权分别是 $2\omega_3$ 与 $2\omega_4$。于是三件同为 $35$ 维的东西是由三重对称联系起来的三种不同模。更一般的三线性形式模型可对照 [Vistoli, Notes on Clifford Algebras, Spin Groups and Triality，§10](https://homepage.sns.it/vistoli/clifford.pdf)。

## 习题

[查看本章题解](SOLUTIONS.md#第二十七章)

<div data-mb-exercise="ch27-ex01">

**练习 27.1。** 写出 $\theta$ 对权的作用矩阵（以 $e_1,\ldots,e_4$ 为基、用扭转方向）。验证它循环三条端点根并固定中央根；它是由交换坐标并改符号得到的矩阵吗？

</div>

<div data-mb-exercise="ch27-ex02">

**练习 27.2。** 在自然模上用等距变换交换 $u_4,\xi_4$ 而固定其余六向量。证明其共轭在根系上交换 $\alpha_3,\alpha_4$，并说明扭转后哪一份八维模保持同构、哪两份交换。

</div>

<div data-mb-exercise="ch27-ex03">

**练习 27.3。** 对任一八维模 $M$，令 $B_M(X,Y)=\operatorname{tr}(\rho_M(X)\rho_M(Y))$。通过 Cartan 权核对 $B_V(H_i,H_j)$ 和 $B_{S^\pm}(H_i,H_j)$，再用不变性说明它们在整个 $\mathfrak g$ 上相同。

</div>

<div data-mb-exercise="ch27-ex04">

**练习 27.4。** 证明 $\operatorname{Hom}_{\mathfrak g}(V\otimes S^+,S^-)$ 为一维，由 Clifford 乘法张成。可用上一章的交叉块分解，再用正交归一基上的偶数次符号翻转证明 $\operatorname{Hom}_{\mathfrak g}(\bigwedge^3 V,V)=0$。

</div>

<div data-mb-exercise="ch27-ex05">

**练习 27.5。** 对 $D_n$（$n\ge5$），写出同一类型的简单根以及分支处三个臂的长度。解释为什么这个图不再允许三循环，并用三个表示的维数直接排除轮换自然模与两个半自旋模的李代数自同构。

</div>
