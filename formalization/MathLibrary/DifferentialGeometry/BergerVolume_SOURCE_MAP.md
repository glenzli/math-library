# Exercise 23.4 — actual Berger sphere volume and Hopf fiber integral

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter 23 lines 100–104 and paired complete solution lines 1445–1449. Context lines 7–12, 25–30 and 58–68. No overlap with previously verified Proposition 23.1 (native Riemannian submersion) or Exercise 23.1 (distances).

原书本题及配对答案完整。直接使用已核验的真实 HopfNative 原生三球/二球及真距离模型相位轨道。以实际复坐标的正交补 n=(-conj z₁,conj z₀) 构造范数一的复直线，实际原生切向嵌入值域证明 n, in 的真实唯一切向存在；由与真实竖直生成元 iz 的实际正交性和实维三证明圆度量正交基。这一基的两水平向量经真实 dp 等距，竖直被杀，真实竖直线性泛函在两水平上为零且在竖直上为一，正对应原 η=Im(z*dz)。实际新度量正定，Gram 矩阵严格为 diag(1,1,ε²)，圆 Gram 为 I；体积密度从实际矩阵行列式比平方根推导，不预设缩放常数。两水平真实底面正交与单竖直块体现原解的局部体积分解。真实圆球面测度采用 Mathlib 欧氏测度诱导球面测度，直接复用其球全空间公式及欧氏4维单位球体积公式得三球体积2π²；真实密度下 withDensity 实际积分得到新总量。底球物理内积恰为实际欧氏球面内积四分之一，真实二维 Gram 行列式缩放1/16，所以面积密度为1/4；标准欧氏3维球体积及球面测度计算给物理底球面积π。实际相位曲线用 e^(it)z 构造，借余弦正弦表达证明真光滑和实际环境导数，再用真流形链式律证明原生速度就是竖直 iz。真实矩阵投影和相位纤维定理证明全轨道恰为真正 Hopf 纤维；相位相同精确等价相差2π整数倍。新度量下速度为ε，实际区间弧长积分为2πε。实际底球面积测度上的非负积分，对每个真实 Hopf 纤维任选满射原像作为起点并用独立于起点的真实全周弧长，给第二次体积计算2π²ε，与总空间真实密度计算相等。未使用未证的一般 Riemannian coarea，也不声称一般公式或 Berger 曲率。

Exact source SHA256: 0c33019ef86ebbbbbac014bed1f83b54dc41b26327920a937e7e4ed6b116ad48

Exact paired solution SHA256: 7cd3cc367ee43d4d48e035f0869b8c05c81d725aac1fdf9127af3ce4ed1d068c
