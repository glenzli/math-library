# 有限相干矩阵的相位反演与最优截断

该页仅登记《数学光学相干性》第四章的真实矩阵与积分对象。

命题 #h-39d91f7df9edae4e（两相位反演）：平方可积振幅产生相干矩阵 $K$，记两单路强度 $I_i,I_j$ 及两路带相位合振幅的平均读数 $J_{ij}(\phi)$。则 $K_{ij}=(J_{ij}(0)-I_i-I_j)/2+i(I_i+I_j-J_{ij}(\pi/2))/2$。只用最大、最小读数不能辨别非零交叉项的相位。

定理 #h-a17fa4b82f548a7f（最优有限模态截断）：任意复正半定矩阵 $K\in\mathbb C^{m\times m}$ 取非负降序特征值 $\lambda_1,\ldots,\lambda_m$ 及标准正交特征基 $v_i$，令 $0\le h\le m$，$K_h=\sum_{i\le h}\lambda_i v_i v_i^*$。则 $K_h\succeq0$，秩不超过 $h$；任意复矩阵 $B$ 若秩不超过 $h$，均有 $\|K-B\|_F^2\ge\sum_{i>h}\lambda_i^2$，且 $B=K_h$ 取等号。Frobenius 平方范数是全部复矩阵元模平方之和。任意 $N\in\mathbb C^{m\times h}$ 满足 $N^*N=I$ 时，保留总平均强度 $\operatorname{tr}(N^*KN)\le\sum_{i\le h}\lambda_i$，前 $h$ 个特征向量作列可达等号。允许 $h=0$ 与 $h=m$，同特征值下任选正交基。

习题 #h-0271d614a0511cf7（两次相位读数）：给定 $I_1=2,I_2=5,J_{12}(0)=9,J_{12}(\pi/2)=3$，求相干矩阵、另两个相位读数、可见度、可实现性及最少形状数。

解答 #h-31b94214c3b2c797（对应 @h-0271d614a0511cf7）：$K=\bigl(\begin{smallmatrix}2&1+2i\\1-2i&5\end{smallmatrix}\bigr)$，$J_{12}(\phi)=7+2\cos\phi-4\sin\phi$；$J_{12}(\pi)=5$、$J_{12}(3\pi/2)=11$、可见度 $V=2\sqrt{5}/7$。$K$ 正定（行列式 $5$），可在真实概率空间实现，秩二；恰需两种确定形状与相应随机系数。

习题 #h-ec47d09717c21be3（丢一个弱模）：给定 $K=\bigl(\begin{smallmatrix}5&2&0\\2&5&0\\0&0&4\end{smallmatrix}\bigr)$，求最优秩二截断、Frobenius 误差范数、保留总强度及 $c=(1,-1,0)^\mathsf T/\sqrt2$ 的截断前后输出。

解答 #h-5bbea0f37f4666d3（对应 @h-ec47d09717c21be3）：正交特征向量为归一化对称、第三坐标和归一化反对称方向，对应降序特征值 $7,4,3$。$K_2=\bigl(\begin{smallmatrix}7/2&7/2&0\\7/2&7/2&0\\0&0&4\end{smallmatrix}\bigr)$ 为最优秩二截断，Frobenius 误差为 $3$，其迹 $11$（原迹 $14$）。给定反对称增益方向的输出由 $3$ 降为零。
