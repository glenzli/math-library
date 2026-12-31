# Exercise 51.3 — actual radius-two sphere and sharp comparison

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03; chapter51 lines137–141, answer2542–2546, context111–121.

原51.3完整题和配答。真实四实维C²中的Mathlib原生S³单位球面通过实际半径2嵌入覆盖半径2真球面，真mfderiv、正定本征度量，真实单位外法向导数读出第二基本型=−g/2。教材已给球面Gauss恒曲率公式，构造实际度量的线性曲率算子并核对真第二基本型Gauss配对，实际三维切空间trace得Ric=g/2；实际常值权函数mfderiv=0，零梯度实际度量配对及零梯度微分/Hessian=0，N=9修正为零。对真正全部切空间方向证明有限有效维曲率下界8κ g当且仅当κ≤1/16，取等可行。复用HopfDistance真实有限分段C¹路径及角距离下界/实现、complex_orth，任意实际半径2路径可逆归一化且保C¹，实际半径2嵌入路径导数范数积分乘2，真实长度下确界是2 arccos⟨p,q⟩，全部实际点对≤2π且取反足实现，真距离集合上确界直径2π，模型4π、比例2、严格。Gauss公式本身为教材明确前置，不冒称一般LC连接/Bonnet–Myers。

Exact source SHA256: e3c3ddd58f070cef7038490e155794429b0f71603edc0c14fa568d8120f7f52c

Exact answer SHA256: 69f705a76772b18b62b6cdfab5584fd2bc286e651d1968f29baea14f88d1d6f6
